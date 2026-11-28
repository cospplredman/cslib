/-
Copyright (c) 2026 cospplredman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cos
-/
module

public import Mathlib.Data.Nat.Basic
public import Cslib.Languages.LambdaCalculus.Unscoped.Untyped.BetaReduction
public import Cslib.Languages.LambdaCalculus.Named.Untyped.AlphaQuotient
public import Cslib.Languages.LambdaCalculus.Named.Untyped.Basic
public import Cslib.Languages.LambdaCalculus.Named.Untyped.AlphaEquivVariants.Equalities
public import Cslib.Languages.LambdaCalculus.Named.Untyped.AlphaEquivVariants.Swap
public import Cslib.Languages.LambdaCalculus.Named.Untyped.RenameProperties
public import Cslib.Languages.LambdaCalculus.Named.Untyped.AlphaEquivProperties
public import Cslib.Foundations.Data.HasFresh

/-!
# Bisimulation for Named and Unscoped LC

... TODO
-/

open Cslib.LambdaCalculus

private abbrev DBTerm := Unscoped.Untyped.Term
private abbrev LCTerm := Named.Untyped.Term Nat
private abbrev AQTerm := Named.Untyped.TermAlpha Nat

def TSize (t : LCTerm) :=
  match t with
  | .var _ => 1
  | .abs _ b => TSize b + 1
  | .app a b => TSize a + TSize b + 1

theorem rename_eq_TSize (m : LCTerm) (x y : Nat) : TSize (m.rename x y) = TSize m := by
  induction m <;> simp_all!;

def LCToDB (t : LCTerm) (ctx : List Nat) : DBTerm :=
  match t with
  | .var x =>
    match ctx.findIdx? (· = x) with
    | .some n => .var n
    | .none => .var (x + ctx.length)
  | .app a b =>
    .app (LCToDB a ctx) (LCToDB b ctx)
  | .abs x b =>
    .abs (LCToDB b (x :: ctx))

-- TODO figure out why this is triggering...
set_option linter.style.whitespace false

theorem rename_LCToDB (t : LCTerm) (x y : Nat) (ctx : List Nat) (p1 : y ≠ x ∧ y ∉ t.vars ∧ y ∉ ctx)
    (p2 : x ∈ ctx) : LCToDB t ctx = LCToDB (t.rename x y) (ctx.map (Equiv.swap x y)) := by
  induction t generalizing ctx;
  · rename_i X;
    by_cases x = X;
    · have : (fun x => decide (x = X)) = ((fun x => decide (x = y)) ∘ ⇑(Equiv.swap X y)) :=
        by grind;
      simp_all!;
      split;
      · rfl;
      grind;
    · rename_i h;
      simp_all! only [ne_eq, Named.Untyped.Term.vars, Finset.mem_singleton, LCToDB,
        Named.Untyped.Term.rename, List.findIdx?_map, List.length_map];
      have : List.findIdx? (fun x => decide (x = X)) ctx = List.findIdx?
          ((fun x_1 => decide (x_1 = if X = x then y else X)) ∘ ⇑(Equiv.swap x y)) ctx := (by
        have := p1.2.1;
        clear p1 p2 h;
        induction ctx;
        · simp;
        rename_i ih;
        simp_all! [List.findIdx?_cons];
        split <;> grind;)
      rw [←this];
      split;
      · rfl;
      split <;> simp_all!;
  · simp_all!; grind;
  · simp_all!;

theorem eq_LCToDB_var (x y : Nat) (cx cy : List Nat) (p1 : cx.length = cy.length) :
    LCToDB (.var x) cx = LCToDB (.var y) cy ↔
    (x ∈ cx ∧ y ∈ cy ∧ cx.findIdx? (· = x) = cy.findIdx? (· = y)) ∨ (x ∉ cx ∧ y ∉ cy ∧ x = y) := by
  apply Iff.intro;
  · intro a1;
    by_cases (x ∈ cx ∧ y ∈ cy ∧ List.findIdx? (fun x_1 => decide (x_1 = x)) cx =
        List.findIdx? (fun x => decide (x = y)) cy)
    · simp_all!;
    apply Or.inr;
    rename_i h1;
    rw [not_and] at h1;
    simp_all! only [LCToDB, p1];
    by_cases x ∈ cx <;> simp_all!;
    · rename_i h2;
      · have : List.findIdx? (fun x_1 => decide (x_1 = x)) cx =
            some (List.findIdx (fun x_1 => decide (x_1 = x)) cx) := (by
          apply List.findIdx?_eq_some_of_exists
          exists x; grind;)
        simp_all!;
        split at a1 <;> simp_all!;
        · have : List.findIdx? (fun x => decide (x = y)) cy = none := (by
            apply List.findIdx?_eq_none_iff.mpr; grind;)
          grind;
        grind;
    have h1 : List.findIdx? (fun x_1 => decide (x_1 = x)) cx = none := (by
      apply List.findIdx?_eq_none_iff.mpr; grind;)
    simp_all!;
    split at a1 <;> simp_all!;
    · rename_i heq;
      have := List.of_findIdx?_eq_some heq
      grind;
    grind;
  intro a1;
  rcases a1;
  · simp_all!;
    split;
    · rfl;
    induction cy <;> grind;
  simp_all!;
  have h1 : List.findIdx? (fun x => decide (x = y)) cx = none := (by
    apply List.findIdx?_eq_none_iff.mpr; grind;)
  have h2 : List.findIdx? (fun x => decide (x = y)) cy = none := (by
    apply List.findIdx?_eq_none_iff.mpr; grind;)
  rw [h1, h2];

def IsαEq' (a b : LCTerm) (cx cy : List Nat) : Bool :=
  match a, b with
  | .var x, .var y => (x ∈ cx ∧ y ∈ cy ∧ cx.findIdx? (· = x) = cy.findIdx? (· = y)) ∨ (x ∉ cx ∧ y ∉ cy ∧ x = y)
  | .app p q, .app p' q' => IsαEq' p p' cx cy ∧ IsαEq' q q' cx cy
  | .abs x p, .abs x' p' => IsαEq' p p' (x :: cx) (x' :: cy)
  | _, _ => false

theorem IsαEq'.var (a : Nat) : ∀cx cy, cx.findIdx? (· = a) = cy.findIdx? (· = a) → IsαEq' (.var a)
    (.var a) cx cy := by
  intro cx cy;
  by_cases a ∈ cx <;> intro a1;
  · have : List.findIdx? (fun x => decide (x = a)) cx =
        some (List.findIdx (fun x => decide (x = a)) cx) := (by
      apply List.findIdx?_eq_some_of_exists; grind;)
    have := List.of_findIdx?_eq_some
      (by
        apply Eq.trans (Eq.symm a1);
        exact this;)
    simp_all!; grind;
  case neg;
  have : List.findIdx? (fun x => decide (x = a)) cx = none :=
    (by apply List.findIdx?_eq_none_iff.mpr; grind;)
  simp_all!; grind;

theorem IsαEq'.app (a b a' b' : LCTerm)
    : ∀cx cy, IsαEq' a a' cx cy → IsαEq' b b' cx cy → IsαEq' (.app a b) (.app a' b') cx cy := by
  simp_all!;

theorem IsαEq'.symm (a b : LCTerm) (cx cy : List Nat) : IsαEq' a b cx cy → IsαEq' b a cy cx := by
  intro a1;
  induction a generalizing b cx cy <;> cases b <;> simp_all!;
  grind;

theorem IsαEq'_LCToDB (t t' : LCTerm) (cx cy : List Nat) (p1 : IsαEq' t t' cx cy)
    (p2 : cx.length = cy.length) : LCToDB t cx = LCToDB t' cy := by
  induction t generalizing t' cx cy <;> cases t' <;> simp_all?!;
  · rcases p1 <;> simp_all!;
    · split <;> simp_all!;
      grind;

    rename_i x' x _;
    have : List.findIdx? (fun x_1 => decide (x_1 = x)) cx = none := (by
      apply List.findIdx?_eq_none_iff.mpr; grind;)
    have : List.findIdx? (fun x_1 => decide (x_1 = x)) cy = none := (by
      apply List.findIdx?_eq_none_iff.mpr; grind;)

    split <;> split <;> simp_all!;
  · grind;
  · grind;

theorem LCToDB_IsαEq' (t t' : LCTerm) (cx cy : List Nat) (p1 : LCToDB t cx = LCToDB t' cy)
  (p2 : cx.length = cy.length) : IsαEq' t t' cx cy := by
  induction t generalizing t' cx cy <;> cases t' <;> simp_all!;
  rw [←eq_LCToDB_var]
  simp_all!; assumption;
  all_goals grind;

theorem IsαEq'_push' (n : Nat) (t t' : LCTerm) (p0 : TSize t + TSize t' ≤ n) (y : Nat)
    (cx cy : List Nat) (p0 : cx.length = cy.length)
    (p1 : IsαEq' t t' cx cy)
    : IsαEq' t t' (cx ++ [y]) (cy ++ [y]) := by
  induction n generalizing t t' cx cy <;> cases t <;> cases t' <;> simp_all!;

  · rcases p1 <;> simp_all!;
    · rw [Option.or.eq_def];
      split <;> simp_all!;
      grind;
    grind;

  grind;
  grind;

theorem IsαEq'_push (t t' : LCTerm) (y : Nat) (cx cy : List Nat) (p0 : cx.length = cy.length)
    (p1 : IsαEq' t t' cx cy)
    : IsαEq' t t' (cx ++ [y]) (cy ++ [y]) := by
  apply IsαEq'_push';
  · rfl;
  all_goals simp_all!;

theorem αEq_IsαEq'' (n : Nat) (a b : LCTerm) (p0 : TSize a + TSize b ≤ n) (p1 : a =α b)
    : IsαEq' a b [] [] := by
  induction n generalizing a b <;> cases p1 <;> simp_all!;
  · rw [LCToDB_IsαEq'];
    · rename_i y x x' M N ih _ _
      have h1 := rename_LCToDB M x y [x] (by grind) (by grind)
      have h2 := rename_LCToDB N x' y [x'] (by grind) (by grind)
      simp_all!;
      apply IsαEq'_LCToDB;
      · have := IsαEq'_push (M.rename x y) (N.rename x' y) y [] []
          (by grind)
          (by
            apply ih;
            · simp_all! [rename_eq_TSize];
              omega;
            assumption;)
        simp_all!;
      simp_all!;
    grind;
  grind;

theorem αEq_IsαEq' (a b : LCTerm) (p1 : a =α b) : IsαEq' a b [] [] := by
  apply αEq_IsαEq'';
  · rfl;
  assumption;

theorem IsαEq'_pop' (n : Nat) (t t' : LCTerm) (p0 : TSize t + TSize t' ≤ n) (y : Nat)
    (cx cy : List Nat) (p0 : cx.length = cy.length)
    (p1 : IsαEq' t t' (cx ++ [y]) (cy ++ [y]))
    : IsαEq' t t' cx cy := by
  induction n generalizing t t' cx cy <;> cases t <;> cases t' <;> simp_all!
  case succ.abs.abs =>
    grind;
  case succ.app.app =>
    grind;
  rename_i ih _ x x';
  rcases p1 <;> try simp_all!;
  case succ.var.var.inr =>
    grind;
  rw [←eq_LCToDB_var];
  · simp_all!;
    · (repeat' split) <;> simp_all!;
      · rename_i h1 _;
        have := List.findIdx?_eq_some_iff_getElem.mp h1
        grind;
      · rename_i h1;
        have := List.findIdx?_eq_some_iff_getElem.mp h1
        grind;
      grind;
  grind;

theorem IsαEq'_pop (t t' : LCTerm) (y : Nat) (cx cy : List Nat) (p0 : cx.length = cy.length)
    (p1 : IsαEq' t t' (cx ++ [y]) (cy ++ [y]))
    : IsαEq' t t' cx cy := by
  apply IsαEq'_pop' (y := y);
  · rfl;
  all_goals simp_all!;

theorem IsαEq'_αEq' (n : Nat) (a b : LCTerm) (p0 : TSize a + TSize b ≤ n) (p1 : IsαEq' a b [] [])
    : a =α b := by
  induction n generalizing a b <;> cases a <;> cases b <;> simp_all!;
  · apply Named.Untyped.Term.AlphaEquiv.refl;
  · rename_i x' M x N ih;

    obtain ⟨y, yh⟩ := Cslib.HasFresh.fresh_exists (M.vars ∪ N.vars ∪ {x', x})
    apply Named.Untyped.Term.AlphaEquiv.abs yh;
    apply ih;
    · simp_all [rename_eq_TSize];
      omega;

    have h1 := rename_LCToDB M x' y [x'] (by grind;) (by grind;)
    have h2 := rename_LCToDB N x y [x] (by grind;) (by grind;)
    have h3 := IsαEq'_LCToDB _ _ _ _ p1 (by grind)

    rw [h1, h2] at h3;
    simp only [List.map_cons, Equiv.swap_apply_left, List.map_nil] at h3;
    have := LCToDB_IsαEq' _ _ _ _ h3 (by grind)
    apply IsαEq'_pop (y := y)
    · simp_all!;
    simp_all!;

  apply Named.Untyped.Term.AlphaEquiv.app <;> grind;

theorem IsαEq'_αEq (a b : LCTerm) (p1 : IsαEq' a b [] []) : a =α b := by
  apply IsαEq'_αEq';
  · rfl;
  assumption;

theorem IsαEq'_iff_αEq (a b : LCTerm) : IsαEq' a b [] [] ↔ a =α b := by
  apply Iff.intro;
  · apply IsαEq'_αEq;
  apply αEq_IsαEq';

instance : DecidableRel  (fun (a b : LCTerm) => a =α b) := fun a b => by
  apply decidable_of_bool (IsαEq' a b [] [])
  apply IsαEq'_iff_αEq;

-- c separates the binders and free variables
def DBToLC (t : DBTerm) (k c : Nat) : LCTerm :=
  match t with
  | .var x =>
    if x ≥ k then .var (x - k) else .var (k + c - 1 - x)
  | .app a b => .app (DBToLC a k c) (DBToLC b k c)
  | .abs b => .abs (k + c) (DBToLC b (k + 1) c)

def DBctx (k c : Nat) : List Nat :=
  match k with
  | .zero => []
  | .succ n => (n + c) :: (DBctx n c)

def MaxOffset (t : DBTerm) : Nat :=
  match t with
  | .var x => x
  | .abs p => MaxOffset p
  | .app a b => max (MaxOffset a) (MaxOffset b)

theorem DBctx_length (k c : Nat) : (DBctx k c).length = k := by
  induction k <;> simp_all!;

theorem DBctx_lt_k (a k c : Nat) : a ∈ (DBctx k c) ↔ (c ≤ a ∧ a < k + c) := by
  induction k <;> simp_all!;
  grind;

theorem DBctx_findIdx_none (a k c : Nat)
    : (k = 0 ∨ a < c ∨ k + c ≤ a) ↔ List.findIdx? (fun x => decide (x = a)) (DBctx k c) = none := by
  apply Iff.intro;
  · intro p1;
    apply List.findIdx?_eq_none_iff.mpr;
    have := DBctx_lt_k a k c |>.mp;
    have : a ∉ DBctx k c := by grind;
    grind;
  intro p1;
  induction k;
  · simp_all!;
  simp_all! only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not, DBctx, List.mem_cons,
    forall_eq_or_imp, Order.add_one_le_iff, not_false_eq_true, implies_true, forall_const];
  rename_i n;
  have : ∀x, c ≤ x ∧ x < n + c → x ≠ a := (by
    intro x xh;
    have := DBctx_lt_k x n c;
    grind;)
  simp_all!;
  grind;

theorem DBctx_findIdx_some (a k c : Nat)
    : k ≠ 0 ∧ c ≤ a ∧ a < k + c ↔ List.findIdx? (fun x => decide (x = a)) (DBctx k c)
    = some (k - 1 - (a - c)) := by
  apply Iff.intro;
  · intro p1;
    induction k generalizing a;
    · simp_all! [List.findIdx?_cons];
    simp_all! only [DBctx, List.findIdx?_cons, decide_eq_true_eq, Order.lt_add_one_iff,
      add_tsub_cancel_right];
    rename_i n ih;
    split;
    · grind;
    simp_all! only [forall_const, Option.map_eq_some_iff];
    exists n - 1 - (a - c);
    grind;
  intro p1;
  induction k generalizing a;
  · simp_all! [List.findIdx?_cons]
  simp_all! only [forall_const, DBctx, List.findIdx?_cons, decide_eq_true_eq, add_tsub_cancel_right,
    Order.lt_add_one_iff]
  rename_i n ih;
  split at p1 <;> simp_all!;
  · grind;
  obtain ⟨a', a'h⟩ := p1;
  have : a' = n - 1 - (a - c) := by grind;
  grind;

theorem LCToDB_DBToLC_MaxOffset (c : Nat) (t : DBTerm) (k : Nat) (p0 : c > MaxOffset t)
    : LCToDB (DBToLC t k c) (DBctx k c) = t := by
  induction t generalizing k c <;> simp_all!;
  · rename_i a;
    split <;> simp_all!;
    · have := DBctx_findIdx_none (a - k) k c |>.mp (by grind;)
      rw [this];
      simp_all [DBctx_length];
    by_cases k = 0;
    · have := DBctx_findIdx_none (k + c - 1 - a) k c |>.mp (by grind;)
      rw [this];
      simp_all!;
    have := DBctx_findIdx_some (k + c - 1 - a) k c |>.mp (by grind;)
    rw [this];
    simp_all!;
    omega;
  rename_i ih;
  have := ih c (k + 1);
  simp_all!;

def AQToDB : AQTerm → DBTerm := Quot.lift (LCToDB · []) (by
    intro a b ah;
    apply IsαEq'_LCToDB _ _ _ _ (IsαEq'_iff_αEq _ _ |>.mpr ah);
    rfl;)

def DBToAQ := (fun x => Named.Untyped.TermAlpha.mk (DBToLC x 0 (MaxOffset x + 1)))

theorem AQToDB_Surjective : Function.Surjective AQToDB := by
  intro b;
  exists Named.Untyped.TermAlpha.mk (DBToLC b 0 (MaxOffset b + 1));
  exact LCToDB_DBToLC_MaxOffset (MaxOffset b + 1) b 0 (by grind)

theorem AQToDB_Injective : Function.Injective AQToDB := by
  intro x y h1;
  induction x using Quot.ind;
  induction y using Quot.ind;
  apply Quot.sound;
  rename_i x' y';
  exact IsαEq'_iff_αEq _ _ |>.mp (LCToDB_IsαEq' _ _ _ _ h1 (by grind));

theorem AQToDB_Bijective : Function.Bijective AQToDB := ⟨AQToDB_Injective, AQToDB_Surjective⟩

theorem AQToDB_LeftInverse : Function.LeftInverse AQToDB DBToAQ := by
  intro x;
  exact LCToDB_DBToLC_MaxOffset (MaxOffset x + 1) x 0 (by grind)

theorem AQToDB_RightInverse : Function.RightInverse AQToDB DBToAQ := by
  exact Function.rightInverse_of_injective_of_leftInverse AQToDB_Injective AQToDB_LeftInverse;

inductive sEq : LCTerm → DBTerm → Prop where
  | var (x y : Nat) : sEq (.var x) (.var y)
  | app (a b : LCTerm) (a' b' : DBTerm) (p1 : sEq a a') (p2 : sEq b b')
    : sEq (.app a b) (.app a' b')
  | abs (x : Nat) (p : LCTerm) (p' : DBTerm) (p1 : sEq p p') : sEq (.abs x p) (.abs p')
