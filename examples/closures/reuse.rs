use closures::{apply_bit, branch};

fn main() {
    let f = branch(true);
    let first = apply_bit(f, false);
    println!("{}", apply_bit(f, first));
}
