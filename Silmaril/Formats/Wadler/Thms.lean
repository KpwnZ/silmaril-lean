module

public import Silmaril.Formats.Wadler.Defs
import Silmaril.Proofs.Formats.Wadler.Basic

/-!
# Laws for the Wadler document algebra and renderer

Exact rendering/measurement laws, the equational theory of the algebra under
observational equivalence `Doc.Equiv`, the `group` layout-choice laws, and
width-boundary / nesting examples. See `Defs` for the semantics and the
documented deviations from Wadler's *A prettier printer*.

* **Measurement** (`Proofs`): `flatW_eq_length`, `spaces_length`.
* **Equation lemmas**: `render_nil`, `render_text`, `render_line`, `render_cat`,
  `render_nest`, `render_group_fit`, `render_group_break`; the newline/column
  law `render_line_col`.
* **Equivalence relation**: `Equiv.refl`, `Equiv.symm`, `Equiv.trans`, with the
  congruences `cat_congr`, `nest_congr`.
* **Monoid laws**: `nil_cat`, `cat_nil`, `cat_assoc`.
* **`text` laws**: `text_append` (homomorphism), `text_empty`.
* **`nest` laws**: `nest_nest`, `nest_zero`, `nest_nil`, `nest_text`, `nest_cat`.
* **`group` laws**: `group_nil`, `group_text`, `group_group` (idempotence), and
  `pretty_group_flat` — a document whose flat width fits the width is rendered
  flat.
* **Examples**: width-boundary (`ab`) and nesting (`foobar`) layouts, checked by
  `rfl`.
-/

@[expose] public section

namespace Silmaril.Formats.Wadler

namespace Doc

/-! ## Measurement laws (proved in `Proofs`) -/

/-- `flatW` counts exactly the characters of the flat rendering. -/
theorem flatW_eq_length (d : Doc) : (flat d).length = flatW d :=
  Silmaril.Proofs.Formats.Wadler.flatW_eq_length d

/-- `spaces n` is exactly `n` characters wide. -/
theorem spaces_length (n : Nat) : (spaces n).length = n :=
  Silmaril.Proofs.Formats.Wadler.spaces_length n

/-! ## Equation lemmas for `render` -/

theorem render_nil (w i k : Nat) : render w i k .nil = ("", k) := rfl

theorem render_text (w i k : Nat) (s : String) :
    render w i k (.text s) = (s, k + s.length) := rfl

theorem render_line (w i k : Nat) : render w i k .line = ("\n" ++ spaces i, i) := rfl

theorem render_cat (w i k : Nat) (x y : Doc) :
    render w i k (.cat x y) =
      (let rx := render w i k x; let ry := render w i rx.2 y; (rx.1 ++ ry.1, ry.2)) := rfl

theorem render_nest (w i k j : Nat) (x : Doc) :
    render w i k (.nest j x) = render w (i + j) k x := rfl

/-- A `group` whose flat width fits the remaining columns is rendered flat. -/
theorem render_group_fit {w i k : Nat} {x : Doc} (h : k + flatW x ≤ w) :
    render w i k (.group x) = (flat x, k + flatW x) := by
  simp [render, h]

/-- A `group` whose flat width does not fit is rendered with its breaks. -/
theorem render_group_break {w i k : Nat} {x : Doc} (h : ¬ k + flatW x ≤ w) :
    render w i k (.group x) = render w i k x := by
  simp [render, h]

/-- **Newline/column law**: after a breaking `line`, the column is the current
indentation. -/
theorem render_line_col (w i k : Nat) : (render w i k .line).2 = i := rfl

/-! ## `Equiv` is an equivalence relation, with congruences -/

theorem Equiv.refl (x : Doc) : Equiv x x := fun _ _ _ => rfl

theorem Equiv.symm {x y : Doc} (h : Equiv x y) : Equiv y x := fun w i k => (h w i k).symm

theorem Equiv.trans {x y z : Doc} (h₁ : Equiv x y) (h₂ : Equiv y z) : Equiv x z :=
  fun w i k => (h₁ w i k).trans (h₂ w i k)

/-- Concatenation is a congruence for `Equiv`. -/
theorem cat_congr {x x' y y' : Doc} (hx : Equiv x x') (hy : Equiv y y') :
    Equiv (.cat x y) (.cat x' y') := by
  intro w i k; simp only [render]; rw [hx w i k, hy w i (render w i k x').2]

/-- `nest i` is a congruence for `Equiv`. -/
theorem nest_congr (a : Nat) {x x' : Doc} (h : Equiv x x') :
    Equiv (.nest a x) (.nest a x') := by
  intro w i k; simp only [render]; exact h w (i + a) k

/-! ## Monoid laws (`nil`, `cat`) -/

theorem nil_cat (x : Doc) : Equiv (.cat .nil x) x := by
  intro w i k; simp [render]

theorem cat_nil (x : Doc) : Equiv (.cat x .nil) x := by
  intro w i k; simp [render]

theorem cat_assoc (x y z : Doc) :
    Equiv (.cat (.cat x y) z) (.cat x (.cat y z)) := by
  intro w i k; simp [render, String.append_assoc]

/-! ## `text` laws -/

/-- `text` is a monoid homomorphism: concatenated texts render as a single text. -/
theorem text_append (s t : String) :
    Equiv (.cat (.text s) (.text t)) (.text (s ++ t)) := by
  intro w i k; simp [render, String.length_append, Nat.add_assoc]

theorem text_empty : Equiv (.text "") .nil := by
  intro w i k; simp [render]

/-! ## `nest` laws -/

theorem nest_nest (a b : Nat) (x : Doc) :
    Equiv (.nest a (.nest b x)) (.nest (a + b) x) := by
  intro w i k; simp [render, Nat.add_assoc]

theorem nest_zero (x : Doc) : Equiv (.nest 0 x) x := by
  intro w i k; simp [render]

theorem nest_nil (a : Nat) : Equiv (.nest a .nil) .nil := by
  intro w i k; simp [render]

theorem nest_text (a : Nat) (s : String) : Equiv (.nest a (.text s)) (.text s) := by
  intro w i k; simp [render]

theorem nest_cat (a : Nat) (x y : Doc) :
    Equiv (.nest a (.cat x y)) (.cat (.nest a x) (.nest a y)) := by
  intro w i k; simp [render]

/-! ## `group` laws -/

theorem group_nil : Equiv (.group .nil) .nil := by
  intro w i k; by_cases h : k ≤ w <;> simp [render, flat, flatW, h]

theorem group_text (s : String) : Equiv (.group (.text s)) (.text s) := by
  intro w i k; by_cases h : k + s.length ≤ w <;> simp [render, flat, flatW, h]

/-- `group` is idempotent. -/
theorem group_group (x : Doc) : Equiv (.group (.group x)) (.group x) := by
  intro w i k; by_cases h : k + flatW x ≤ w <;> simp [render, flat, flatW, h]

/-- A document whose flat width fits the page width is rendered flat. -/
theorem pretty_group_flat {w : Nat} {d : Doc} (h : flatW d ≤ w) :
    pretty w (.group d) = flat d := by
  simp [pretty, render_group_fit (i := 0) (k := 0) (by simpa using h)]

/-! ## Examples: width boundaries and nesting -/

/-- `"a" <line> "b"`, grouped: flat width is 3. -/
def ab : Doc := .group (.cat (.text "a") (.cat .line (.text "b")))

example : flatW ab = 3 := rfl
/-- At width 3 the group fits and is laid out flat. -/
example : pretty 3 ab = "a b" := rfl
/-- At width 2 it does not fit, so `line` breaks. -/
example : pretty 2 ab = "a\nb" := rfl

/-- `"foo"` then a 2-indented `<line> "bar"`, grouped: flat width is 7. -/
def foobar : Doc := .group (.cat (.text "foo") (.nest 2 (.cat .line (.text "bar"))))

example : flatW foobar = 7 := rfl
/-- At width 7 the group fits and is laid out flat. -/
example : pretty 7 foobar = "foo bar" := rfl
/-- At width 6 it breaks, and the break is indented by 2. -/
example : pretty 6 foobar = "foo\n  bar" := rfl

end Doc

end Silmaril.Formats.Wadler
