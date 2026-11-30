module

public import Silmaril.Computability.BusyBeaver.Partrec.Defs

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler.Source.Proofs

open Turing.ToPartrec

theorem eval_comp (f g : Code) (v : List Nat) :
    (f.comp g).eval v = (g.eval v).bind (fun w => f.eval w) := rfl

theorem eval_cons (f g : Code) (v : List Nat) :
    (f.cons g).eval v = (f.eval v).bind (fun x =>
      (g.eval v).bind (fun xs => Part.some (x.headI :: xs))) := rfl

theorem eval_case_zero (f g : Code) (xs : List Nat) : (f.case g).eval (0 :: xs) = f.eval xs := rfl

theorem eval_case_succ (f g : Code) (n : Nat) (xs : List Nat) :
    (f.case g).eval ((n + 1) :: xs) = g.eval (n :: xs) := rfl

@[simp] theorem get_eval (i : Nat) (xs : List Nat) :
    (get i).eval xs = Part.some [(xs.drop i).headI] := by
  induction i generalizing xs with
  | zero => simp [get, Part.pure_eq_some]
  | succ i ih =>
    rw [get, eval_comp, show Code.tail.eval xs = Part.some xs.tail from rfl, Part.bind_some,
      ih, ← List.drop_one, List.drop_drop, Nat.add_comm]

private theorem fix_unfold {A B : Type} (f : A →. B ⊕ A) (s : A) :
    f.fix s = (f s).bind (fun x => x.elim Part.some f.fix) := by
  apply Part.ext
  intro b
  rw [PFun.mem_fix_iff, Part.mem_bind_iff]
  constructor
  · rintro (h | ⟨s', h, h'⟩)
    · exact ⟨.inl b, h, Part.mem_some _⟩
    · exact ⟨.inr s', h, h'⟩
  · rintro ⟨b | s', hb, hx⟩
    · cases Part.mem_some_iff.mp hx
      exact Or.inl hb
    · exact Or.inr ⟨s', hb, hx⟩

private def counted (step : Nat → Nat → Part Nat) : Nat → Nat → Nat → Part Nat
  | 0, _, x => Part.some x
  | n + 1, i, x => (step i x).bind (counted step n (i + 1))

private theorem counted_succ_last (step : Nat → Nat → Part Nat) (n i x : Nat) :
    counted step (n + 1) i x = (counted step n i x).bind (step (i + n)) := by
  induction n generalizing i x with
  | zero => simp [counted]
  | succ n ih =>
    change (step i x).bind (counted step (n + 1) (i + 1)) =
      ((step i x).bind (counted step n (i + 1))).bind (step (i + (n + 1)))
    rw [Part.bind_assoc]
    congr 1
    funext v
    rw [ih]
    rw [show i + 1 + n = i + (n + 1) by omega]

private def fixStep (body : Code) (xs : List Nat) : Part (List Nat ⊕ List Nat) :=
  (body.eval xs).map fun v => if v.headI = 0 then .inl v.tail else .inr v.tail

private theorem eval_fix_once (body : Code) (xs : List Nat) :
    (Code.fix body).eval xs =
      (fixStep body xs).bind (fun w => w.elim Part.some (fun xs => (Code.fix body).eval xs)) := by
  exact (congrFun (Code.fix_eval body) xs).trans (fix_unfold (fixStep body) xs)

private theorem loop_eval (g : Code) (a : Nat) (step : Nat → Nat → Part Nat)
    (hg : ∀ i x, g.eval [i, x, a] = (step i x).map (fun y => [y])) (n i x : Nat) :
    (loop g).eval [n, i, x, a] = (counted step n i x).map (fun y => [y]) := by
  induction n generalizing i x with
  | zero =>
    rw [loop, eval_fix_once]
    simp only [fixStep, loopBody, eval_case_zero, pack, eval_cons, Code.nil_eval, Code.zero_eval,
      get_eval, List.drop_succ_cons, List.drop_zero, List.headI_cons, List.tail_cons,
      Part.bind_some, Part.pure_eq_some, Part.map_some, counted]
    rfl
  | succ n ih =>
    rw [loop, eval_fix_once]
    simp only [fixStep, loopBody, eval_case_succ, call, pack, eval_cons, eval_comp, Code.nil_eval,
      Code.zero_eval, Code.succ_eval, get_eval, List.drop_succ_cons, List.drop_zero, List.headI_cons,
      List.tail_cons, Part.bind_some, Part.pure_eq_some, hg, Part.map_bind, Part.bind_map,
      Part.bind_assoc, Part.map_some, reduceCtorEq, ite_false, Sum.elim_inr, counted]
    change (step i x).bind (fun v => (loop g).eval [n, i+1, v, a]) =
      (step i x).bind (fun v => (counted step n (i+1) v).map (fun y => [y]))
    exact congrArg ((step i x).bind) (funext fun v => ih (i + 1) v)

theorem recurse_eval (f g : Code) (a n : Nat) (base : Part Nat) (step : Nat → Nat → Part Nat)
    (hf : f.eval [a] = base.map (fun y => [y]))
    (hg : ∀ i x, g.eval [i, x, a] = (step i x).map (fun y => [y])) :
    (recurse f g).eval [n, a] =
      (Nat.rec (motive := fun _ => Part Nat) base (fun i r => r.bind (step i)) n).map (fun y => [y]) := by
  have h (n : Nat) :
      base.bind (fun x => counted step n 0 x) = Nat.rec (motive := fun _ => Part Nat) base (fun i r => r.bind (step i)) n := by
    induction n with
    | zero => simp [counted]
    | succ n ih =>
      change _ = (Nat.rec (motive := fun _ => Part Nat) base (fun i r => r.bind (step i)) n).bind (step n)
      rw [← ih, Part.bind_assoc]
      congr 1
      funext x
      simpa only [Nat.zero_add] using counted_succ_last step n 0 x
  rw [← h, Part.map_bind]
  simp only [recurse, call, pack, eval_comp, eval_cons, get_eval, Code.zero_eval, Code.nil_eval,
    List.drop_succ_cons, List.drop_zero, List.headI_cons, Part.bind_some, Part.pure_eq_some,
    Part.bind_assoc, hf, Part.bind_map, loop_eval g a step hg]

@[simp] theorem add_eval (a b : Nat) : add.eval [a, b] = Part.some [a + b] := by
  have h := recurse_eval Code.head (Code.succ.comp (get 1)) b a (Part.some b)
    (fun _ x => Part.some (x + 1)) (by simp [Part.pure_eq_some])
    (by intros; simp [eval_comp, -Code.comp_eval])
  unfold add
  rw [h]
  have hval : Nat.rec (motive := fun _ => Part Nat) (Part.some b) (fun _ r => r.bind (fun x => Part.some (x + 1))) a =
      Part.some (b + a) := by
    clear h
    induction a with
    | zero => rfl
    | succ a ih =>
      change ((Nat.rec (motive := fun _ => Part Nat) (Part.some b) (fun _ r => r.bind (fun x => Part.some (x + 1))) a).bind
        (fun x => Part.some (x + 1))) = _
      rw [ih, Part.bind_some]
      rfl
  rw [hval, Part.map_some, Nat.add_comm]

@[simp] theorem sub_eval (a b : Nat) : sub.eval [a, b] = Part.some [a - b] := by
  have he := recurse_eval Code.head (Code.pred.comp (get 1)) a b (Part.some a)
    (fun _ x => Part.some x.pred) (by simp [Part.pure_eq_some])
    (by intros; simp [eval_comp, -Code.comp_eval])
  have hv : Nat.rec (motive := fun _ => Part Nat) (Part.some a) (fun _ r => r.bind (fun x => Part.some x.pred)) b =
      Part.some (a - b) := by
    clear he
    induction b with
    | zero => rfl
    | succ b ih =>
      change ((Nat.rec (motive := fun _ => Part Nat) (Part.some a) (fun _ r => r.bind (fun x => Part.some x.pred)) b).bind
        (fun x => Part.some x.pred)) = _
      rw [ih, Part.bind_some]
      rw [Nat.pred_eq_sub_one, Nat.sub_sub]
  simp only [sub, call, pack, eval_comp, eval_cons, get_eval, Code.nil_eval, Part.pure_eq_some,
    List.drop_succ_cons, List.drop_zero, List.headI_cons, Part.bind_some, he, hv, Part.map_some]

@[simp] theorem mul_eval (a b : Nat) : mul.eval [a, b] = Part.some [a * b] := by
  have h := recurse_eval Code.zero (call add [get 1, get 2]) b a (Part.some 0)
    (fun _ x => Part.some (x + b)) (by simp [Part.pure_eq_some])
    (by intros
        simp [call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval])
  unfold mul
  rw [h]
  have hv : Nat.rec (motive := fun _ => Part Nat) (Part.some 0) (fun _ r => r.bind (fun x => Part.some (x + b))) a =
      Part.some (a * b) := by
    clear h
    induction a with
    | zero => simp
    | succ a ih =>
      change ((Nat.rec (motive := fun _ => Part Nat) (Part.some 0) (fun _ r => r.bind (fun x => Part.some (x + b))) a).bind
        (fun x => Part.some (x + b))) = _
      rw [ih, Part.bind_some, Nat.succ_mul]
  rw [hv, Part.map_some]

end Silmaril.Computability.BusyBeaver.PartrecCompiler.Source.Proofs
