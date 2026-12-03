source_filename = "section-parity.spl"
target triple = "x86_64-pc-windows-msvc"

$folded = comdat any
@value = global i32 1
@unused_data = global i32 77
@callback = global ptr @folded
@llvm.global_ctors = appending global [2 x { i32, ptr, ptr }] [
  { i32, ptr, ptr } { i32 200, ptr @finish_init, ptr null },
  { i32, ptr, ptr } { i32 100, ptr @initialize, ptr null }
]

define internal void @initialize() {
  store volatile i32 20, ptr @value
  ret void
}

define internal void @finish_init() {
  %x = load volatile i32, ptr @value
  %y = mul i32 %x, 2
  store volatile i32 %y, ptr @value
  ret void
}

define linkonce_odr i32 @folded(i32 %x) noinline comdat {
  %y = add i32 %x, 2
  ret i32 %y
}

define i32 @unused_code() { ret i32 77 }

define i32 @main() uwtable {
  %x = load volatile i32, ptr @value
  %f = load volatile ptr, ptr @callback
  %answer = call i32 %f(i32 %x)
  ret i32 %answer
}

!llvm.module.flags = !{!0}
!0 = !{i32 2, !"cfguard", i32 2}
