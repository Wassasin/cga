trait Test {
    fn test(&self) -> bool;
}

struct Example<T>(T);

impl<T> Test for Example<T> {
    fn test(&self) -> bool {
        panic!("Test");
        //~^ panics
    }
}

fn main() {
    let x = Example(42);
    let x: &dyn Test = &x;
    x.test();
}
