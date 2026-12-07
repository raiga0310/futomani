//! Difference-bound matrices for one cluster of integer axes.
//!
//! An edge `right → left` of weight `c` means `left − right ≤ c`.
//! The zero anchor is an extra node. A system is feasible when the
//! closure has no negative cycle. A representative prefers zero and
//! stays inside the bounds implied by variables already chosen.

/// One difference constraint. `None` is the zero anchor.
///
/// The constraint is `left − right ≤ constant`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Diff {
    /// Minuend. `None` is zero.
    pub left: Option<usize>,
    /// Subtrahend. `None` is zero.
    pub right: Option<usize>,
    /// Upper bound on the difference.
    pub constant: i128,
}

/// A feasible point, or `None` when the constraints have no integer solution.
///
/// Variables are assigned in index order. Each value is the feasible
/// integer closest to zero, given the variables already assigned.
#[must_use]
pub(crate) fn solve(var_count: usize, diffs: &[Diff]) -> Option<Vec<i128>> {
    let n = var_count.checked_add(1)?;
    let zero = var_count;
    let mut dist = vec![vec![None; n]; n];
    for index in 0..n {
        relax(&mut dist, index, index, 0);
    }
    for diff in diffs {
        let from = diff.right.unwrap_or(zero);
        let to = diff.left.unwrap_or(zero);
        relax(&mut dist, from, to, diff.constant);
    }
    close(&mut dist);
    if negative_cycle(&dist) {
        return None;
    }
    let mut values = Vec::with_capacity(var_count);
    for index in 0..var_count {
        let (lo, hi) = bounds(&dist, index, zero, &values)?;
        values.push(prefer_zero(lo, hi)?);
    }
    satisfies(&values, diffs).then_some(values)
}

fn relax(dist: &mut [Vec<Option<i128>>], from: usize, to: usize, weight: i128) {
    let Some(row) = dist.get_mut(from) else {
        return;
    };
    let Some(slot) = row.get_mut(to) else {
        return;
    };
    *slot = Some(match *slot {
        Some(current) => current.min(weight),
        None => weight,
    });
}

fn close(dist: &mut [Vec<Option<i128>>]) {
    let n = dist.len();
    for mid in 0..n {
        for from in 0..n {
            for to in 0..n {
                let Some(left) = edge(dist, from, mid) else {
                    continue;
                };
                let Some(right) = edge(dist, mid, to) else {
                    continue;
                };
                let Some(sum) = left.checked_add(right) else {
                    continue;
                };
                relax(dist, from, to, sum);
            }
        }
    }
}

fn edge(dist: &[Vec<Option<i128>>], from: usize, to: usize) -> Option<i128> {
    dist.get(from)?.get(to)?.as_ref().copied()
}

fn negative_cycle(dist: &[Vec<Option<i128>>]) -> bool {
    (0..dist.len()).any(|index| edge(dist, index, index).is_some_and(|weight| weight < 0))
}

/// Tightest finite bounds on `index` from the zero anchor and the assigned prefix.
fn bounds(
    dist: &[Vec<Option<i128>>],
    index: usize,
    zero: usize,
    assigned: &[i128],
) -> Option<(Option<i128>, Option<i128>)> {
    let mut lo = None;
    let mut hi = None;
    if let Some(upper) = edge(dist, zero, index) {
        hi = Some(upper);
    }
    if let Some(gap) = edge(dist, index, zero) {
        lo = Some(gap.checked_neg()?);
    }
    for (earlier, value) in assigned.iter().enumerate() {
        if let Some(gap) = edge(dist, earlier, index) {
            let upper = value.checked_add(gap)?;
            hi = Some(match hi {
                Some(current) => current.min(upper),
                None => upper,
            });
        }
        if let Some(gap) = edge(dist, index, earlier) {
            let lower = value.checked_sub(gap)?;
            lo = Some(match lo {
                Some(current) => current.max(lower),
                None => lower,
            });
        }
    }
    if let (Some(lower), Some(upper)) = (lo, hi)
        && lower > upper
    {
        return None;
    }
    Some((lo, hi))
}

fn prefer_zero(lo: Option<i128>, hi: Option<i128>) -> Option<i128> {
    match (lo, hi) {
        (Some(lo), Some(hi)) if lo > hi => None,
        (Some(lo), Some(hi)) => Some(0_i128.clamp(lo, hi)),
        (Some(lo), None) => Some(lo.max(0)),
        (None, Some(hi)) => Some(hi.min(0)),
        (None, None) => Some(0),
    }
}

fn satisfies(values: &[i128], diffs: &[Diff]) -> bool {
    diffs.iter().all(|diff| {
        let left = diff
            .left
            .map_or(Some(0), |index| values.get(index).copied());
        let right = diff
            .right
            .map_or(Some(0), |index| values.get(index).copied());
        match (left, right) {
            (Some(left), Some(right)) => left
                .checked_sub(right)
                .is_some_and(|delta| delta <= diff.constant),
            _ => false,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{Diff, solve};

    fn diff(left: Option<usize>, right: Option<usize>, constant: i128) -> Diff {
        Diff {
            left,
            right,
            constant,
        }
    }

    #[test]
    fn less_than_picks_zero_and_one() {
        let values = solve(2, &[diff(Some(0), Some(1), -1)]).expect("a < b is feasible");
        assert_eq!(values, vec![0, 1]);
    }

    #[test]
    fn equal_picks_two_zeros() {
        let values = solve(2, &[diff(Some(0), Some(1), 0), diff(Some(1), Some(0), 0)])
            .expect("a == b is feasible");
        assert_eq!(values, vec![0, 0]);
    }

    #[test]
    fn greater_picks_zero_and_negative_one() {
        let values = solve(2, &[diff(Some(1), Some(0), -1)]).expect("a > b is feasible");
        assert_eq!(values, vec![0, -1]);
    }

    #[test]
    fn a_cycle_of_strict_opposites_is_empty() {
        let values = solve(2, &[diff(Some(0), Some(1), -1), diff(Some(1), Some(0), -1)]);
        assert!(values.is_none());
    }

    #[test]
    fn equality_with_a_strict_bound_moves_the_later_variable() {
        // lo, hi, v with v < lo and v == hi.
        let values = solve(
            3,
            &[
                diff(Some(2), Some(0), -1),
                diff(Some(2), Some(1), 0),
                diff(Some(1), Some(2), 0),
            ],
        )
        .expect("v < lo and v == hi is feasible");
        assert_eq!(values, vec![0, -1, -1]);
    }

    #[test]
    fn a_lower_bound_of_one_with_less_than_picks_one_and_two() {
        // a >= 1 and a < b.
        let values = solve(2, &[diff(None, Some(0), -1), diff(Some(0), Some(1), -1)])
            .expect("a >= 1 and a < b is feasible");
        assert_eq!(values, vec![1, 2]);
    }

    #[test]
    fn a_non_negative_carrier_pushes_the_greater_side_up() {
        // a >= 0, b >= 0, b < a. Zero for a would leave b nowhere.
        let values = solve(
            2,
            &[
                diff(None, Some(0), 0),
                diff(None, Some(1), 0),
                diff(Some(1), Some(0), -1),
            ],
        )
        .expect("b < a on a non-negative carrier is feasible");
        assert_eq!(values, vec![1, 0]);
    }
}
