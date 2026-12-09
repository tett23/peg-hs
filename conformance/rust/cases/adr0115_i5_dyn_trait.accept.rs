fn f(x: &dyn Fn()) -> Box<dyn Send> { x(); loop {} }
