mod simple {
    trait Test {
        fn test(&self) {
            panic!("Default impl")
            //~^ panics
        }
    }

    struct StrictAdd;
    struct StrictSub;
    struct DefaultImpl;

    impl Test for StrictAdd {
        fn test(&self) {
            let _ = 2u64.strict_add(500);
            //~^ panics
        }
    }

    impl Test for StrictSub {
        fn test(&self) {
            let _ = 2u64.strict_sub(500);
            // Note: does not panic as no-one actually casts a StrictSub to &dyn Test.
        }
    }

    impl Test for DefaultImpl {}

    pub fn test() {
        // Even though only StrictAdd is instantiated here,
        // the dyn object cast makes it unclear which is being called but we track the cast to &dyn Test.
        let x = StrictAdd;
        let r: &dyn Test = &x;
        r.test();

        // Also instantiate DefaultImpl.
        let x = DefaultImpl;
        let r: &dyn Test = &x;
        r.test();

        // Note: do not cast it to &dyn Test to showcase RTA.
        let _x = StrictSub;
    }
}

mod pr14 {
    //! Test for resolving trait bounds on dyn traits.
    //!
    //! This would fail when only resolving using just identity parameters.

    trait Bound {}
    impl Bound for u8 {}

    trait Validate<T> {
        fn validate(&self);
    }

    struct S;
    impl<T: Bound> Validate<T> for S {
        fn validate(&self) {
            panic!("Should trigger");
            //~^ panics
        }
    }

    pub fn test() {
        let s = S;
        let s: &dyn Validate<u8> = &s;
        s.validate();
    }
}

mod issue15 {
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

    pub fn test() {
        let x = Example(42);
        let x: &dyn Test = &x;
        x.test();
    }
}

mod supertrait {
    trait A {
        fn test(&self) {
            panic!("Test");
            //~^ panics
        }
    }
    trait B: A {}

    struct Example;

    impl A for Example {}
    impl B for Example {}

    pub fn test() {
        let x = Example;
        let r: &dyn B = &x;
        let r: &dyn A = r; // Dyn-to-dyn cast
        r.test();
    }
}

mod static_const {
    trait A: Sync {
        fn test(&self) {
            panic!("Test");
            //~^ panics
        }
    }

    struct Example;
    impl A for Example {}

    static EXAMPLE_DYN: &'static dyn A = &Example;

    pub fn test() {
        EXAMPLE_DYN.test();
    }
}

fn main() {
    simple::test();
    pr14::test();
    issue15::test();
    supertrait::test();
    static_const::test();
}
