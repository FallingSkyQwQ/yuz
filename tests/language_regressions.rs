use yuz::{compile, runtime};

#[test]
fn colon_and_dot_slices_share_half_open_and_aliasing_semantics() {
    let program = compile(
        r#"
        func check(view View[int], first int, second int) {
            assert_eq(view.len(), 2);
            assert_eq(view[0], first);
            assert_eq(view[1], second);
        }
        func main() {
            const xs = [10,20,30,40];
            assert_eq(xs[1:3], xs[1..3]);
            assert_eq(xs[:2], xs[..2]);
            assert_eq(xs[2:], xs[2..]);
            assert_eq(xs[:], xs[..]);
            check(xs[1:3], 20, 30);
            check(xs[:2], 10, 20);
            check(xs[2:], 30, 40);
            assert_eq(xs[0:0].len(), 0);
            assert_eq(xs[4:].len(), 0);
            assert_eq(xs[0], 10);
            const view = xs[1:3];
            view[0] = 99;
            assert_eq(xs[1], 99);
            assert_eq(xs[:][1], 99);
            const indices = [0,2];
            check(xs[indices[0]:indices[1]], 10, 99);
        }
    "#,
    )
    .unwrap();
    runtime::execute(&program).unwrap();
}

#[test]
fn colon_slices_keep_runtime_bounds_checks() {
    for slice in ["xs[0:4]", "xs[3:1]", "xs[-1:2]"] {
        let source = format!("func main(){{const xs=[1,2,3];const value={slice};}}");
        let program = compile(&source).unwrap();
        assert!(runtime::execute(&program).is_err(), "{source}");
    }
}

#[test]
fn typed_empty_lists_remain_usable_after_frontend_checks() {
    let program = compile(
        r#"
        struct Holder { values List[int]; }
        func empty() List[int] { return []; }
        func size(values List[int]) int { return values.len(); }
        func main() {
            const values List[int] = [];
            assert_eq(values.len(), 0);
            values.push(7);
            assert_eq(values[0], 7);
            assert_eq(size([]), 0);
            assert_eq(empty().len(), 0);
            const holder = Holder { values: [] };
            holder.values.push(8);
            assert_eq(holder.values[0], 8);
            const nested List[List[int]] = [[]];
            nested[0].push(9);
            assert_eq(nested[0][0], 9);
        }
    "#,
    )
    .unwrap();
    runtime::execute(&program).unwrap();
}
