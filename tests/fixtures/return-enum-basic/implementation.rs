enum Light {
    Red,
    Green,
}

fn next(l: Light) -> Light {
    if l == Light::Red { Light::Green } else { Light::Red }
}
