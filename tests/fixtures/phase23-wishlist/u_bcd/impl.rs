pub fn binary_coded_decimal(number: i32) -> String {
    // Handle negative numbers by converting to 0
    let num = if number < 0 { 0 } else { number };

    // Convert to string to process each digit
    let digits = num.to_string();

    // Build the BCD string using fold for efficiency
    let bcd = digits.chars().fold(String::new(), |mut acc, digit| {
        // Convert char to digit value and format as 4-bit binary
        let digit_value = digit.to_digit(10).unwrap();
        write!(acc, "{digit_value:04b}").unwrap();
        acc
    });

    format!("0b{bcd}")
}
