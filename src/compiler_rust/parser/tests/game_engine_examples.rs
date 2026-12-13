use simple_parser::{ast::Node, Parser};

fn check_mutators(source: &str, expected: &[&str]) {
    let module = Parser::new(source).parse().expect("game example parses");
    let mut names = Vec::new();
    for item in &module.items {
        if let Node::Impl(block) = item {
            for method in &block.methods {
                if method.is_me_method {
                    names.push(method.name.as_str());
                }
            }
        }
    }
    for name in expected {
        assert!(names.contains(name), "missing mutating method {name}");
    }
}

#[test]
fn fps_callbacks() {
    check_mutators(
        include_str!("../../lib/std/examples/game_engine/fps_demo_unreal.spl"),
        &["fire_weapon", "patrol_behavior", "chase_behavior"],
    );
}

#[test]
fn physics_callbacks() {
    check_mutators(
        include_str!("../../lib/std/examples/game_engine/physics_playground.spl"),
        &["handle_ground_collision", "resolve_collision"],
    );
}

#[test]
fn rpg_callbacks() {
    check_mutators(
        include_str!("../../lib/std/examples/game_engine/rpg_demo_godot.spl"),
        &["cast_spell"],
    );
}
