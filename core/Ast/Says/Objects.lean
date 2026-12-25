import Ast.Path
import Std.Data.String.ToNat
/-! The objects of Backus's FFP (13.2), and what the host's functions of them give. An object is an atom or a sequence of
objects, and equality is equality. `Ob.den` says which object something is that a host keeps, as a number, a text, a list or
a store of cells. -/
namespace Ast

inductive Obj where
  | atom (s : String)
  | seq (xs : List Obj)

namespace Obj
instance : Inhabited Obj := ⟨seq []⟩
/-- φ -/
abbrev nil : Obj := seq []
def items : Obj → List Obj | seq xs => xs | atom _ => []
/-- The selector `i`, counted from 1. -/
def part (x : Obj) (i : Nat) : Obj := if i = 0 then nil else x.items.getD (i - 1) nil
def shown : Obj → String | atom s => s | seq _ => ""
def number : Obj → Nat | atom s => s.toNat?.getD 0 | seq _ => 0
def isAtom : Obj → Bool | atom _ => true | seq _ => false
end Obj

mutual
def Ob.den : Ob → Obj
  | .num n => .atom (toString n)
  | .text s => .atom s
  | .list xs => .seq (dens xs)
  | .cells ⟨t, _, _, _⟩ => .seq (denTree t [])
def dens : List Ob → List Obj
  | [] => []
  | x :: xs => x.den :: dens xs
def denTree : Tree Ob → List Obj → List Obj
  | .leaf, out => out
  | .node _ l k x r, out => denTree l (.seq [.atom "CELL", .atom (Ob.ofAtom k).shown, x.den] :: denTree r out)
end

theorem dens_eq (xs : List Ob) : dens xs = xs.map Ob.den := by
  induction xs with
  | nil => simp [dens]
  | cons x xs ih => simp [dens, ih]

theorem den_ofAtom (k : Atom) : (Ob.ofAtom k).den = .atom (Ob.ofAtom k).shown := by cases k <;> rfl

theorem Tree.into_eq (t : Tree β) (out : List (Atom × β)) : t.into out = t.toList ++ out := by
  induction t generalizing out with
  | leaf => simp [toList, into]
  | node n l k x r ihl ihr =>
    have h := ihl ((k, x) :: r.into [])
    rw [toList, into, into, ihl, ihr, h]
    simp [toList]

theorem denTree_into (t : Tree Ob) (out : List (Atom × Ob)) :
    denTree t (out.map fun c => (Ob.ofCell c).den) = (t.into out).map fun c => (Ob.ofCell c).den := by
  induction t generalizing out with
  | leaf => simp [denTree, Tree.into]
  | node n l k x r ihl ihr =>
    rw [denTree, Tree.into, ← ihl, ihr]
    simp [Ob.ofCell, Ob.den, dens, den_ofAtom]

theorem denTree_eq (t : Tree Ob) : denTree t [] = t.toList.map fun c => (Ob.ofCell c).den := by
  simpa [Tree.toList] using denTree_into t []

namespace Ob

@[simp] theorem den_ofNat (n : Nat) : (ofNat n).den = .atom (toString n) := by simp [ofNat, den]
@[simp] theorem den_ofText (s : String) : (ofText s).den = .atom s := by simp [ofText, den]
@[simp] theorem den_ofList (xs : List Ob) : (ofList xs).den = .seq (xs.map den) := by simp [ofList, den, dens_eq]
@[simp] theorem items_ofList (xs : List Ob) : (ofList xs).items = xs := rfl
@[simp] theorem den_nil : nil.den = .nil := by simp [nil]

theorem den_items (x : Ob) : x.den.items = x.items.map den := by
  cases x with
  | num n => simp [den, Obj.items, items]
  | text s => simp [den, Obj.items, items]
  | list xs => simp [den, Obj.items, items, dens_eq]
  | cells s => obtain ⟨t, a, b, c⟩ := s; simp [den, Obj.items, items, denTree_eq]

theorem den_part (x : Ob) (i : Nat) : (x.part i).den = x.den.part i := by
  unfold part Obj.part
  by_cases h : i = 0
  · simp [h]
  · simp only [beq_iff_eq, h, ite_false, den_items, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x.items[i - 1]? <;> simp

theorem atomic_den (x : Ob) : x.den.isAtom = x.atomic := by
  cases x with
  | cells s => obtain ⟨t, a, b, c⟩ := s; simp [den, Obj.isAtom, atomic]
  | _ => simp [den, Obj.isAtom, atomic]

theorem isNil_iff (x : Ob) : x.isNil = true ↔ x.den = .nil := by
  cases x with
  | num n => simp [den, isNil]
  | text s => simp [den, isNil]
  | list xs => simp [den, isNil, dens_eq]
  | cells s => obtain ⟨t, a, b, c⟩ := s; simp [den, isNil, denTree_eq]

theorem den_shown (x : Ob) : x.den.shown = x.shown := by
  cases x with
  | cells s => obtain ⟨t, a, b, c⟩ := s; simp [den, Obj.shown, shown]
  | _ => simp [den, Obj.shown, shown]

theorem den_number (x : Ob) : x.den.number = x.number := by
  cases x with
  | cells s => obtain ⟨t, a, b, c⟩ := s; simp [den, Obj.number, number]
  | num n => simp only [den, Obj.number, number]; rw [show toString n = n.repr from rfl, Nat.toNat?_repr]; rfl
  | _ => simp [den, Obj.number, number]

theorem den_atom_iff (x : Ob) (s : String) : x.den = .atom s ↔ x.atomic = true ∧ x.shown = s := by
  cases x with
  | cells s => obtain ⟨t, a, b, c⟩ := s; simp [den, atomic]
  | _ => simp [den, atomic, shown]

/-! ### Equality is equality -/

theorem den_eq_seq (y : Ob) (xs : List Obj) : y.den = .seq xs ↔ y.atomic = false ∧ y.items.map den = xs := by
  rw [← den_items, ← atomic_den]
  cases y.den <;> simp [Obj.isAtom, Obj.items]

mutual
theorem eq_iff : ∀ x y : Ob, eq x y = true ↔ x.den = y.den
  | .num n, y => by
    cases y with
    | cells s => obtain ⟨t, a, b, c⟩ := s; simp [eq, den]
    | num m => simp only [eq, den, beq_iff_eq, Obj.atom.injEq]; exact ⟨fun h => h ▸ rfl, fun h => Nat.repr_injective h⟩
    | _ => simp [eq, den]
  | .text s, y => by
    cases y with
    | cells s => obtain ⟨t, a, b, c⟩ := s; simp [eq, den]
    | _ => simp [eq, den]
  | .list xs, y => by
    rw [eq, den, @eq_comm _ (Obj.seq _), den_eq_seq, Bool.and_eq_true, eqs_iff xs y.items, dens_eq, Bool.not_eq_true']
    exact and_congr_right fun _ => ⟨Eq.symm, Eq.symm⟩
  | .cells ⟨t, _, _, _⟩, y => by
    rw [eq, den, eq_comm (a := Obj.seq _), den_eq_seq, Bool.and_eq_true]
    have h := eqTree_iff t y.items
    constructor
    · rintro ⟨h1, h2⟩
      cases e : eqTree t y.items with
      | none => simp [e] at h2
      | some rest =>
        simp only [e, List.isEmpty_iff] at h2
        subst h2
        obtain ⟨ps, hp, hq⟩ := (h []).1 e
        refine ⟨by simpa using h1, ?_⟩
        rw [hp, List.append_nil, hq, denTree_eq]
    · rintro ⟨h1, h2⟩
      have : eqTree t y.items = some [] := (h []).2 ⟨y.items, by simp, by rw [h2, denTree_eq]⟩
      simp [h1, this]
theorem eqs_iff : ∀ xs ys : List Ob, eqs xs ys = true ↔ xs.map den = ys.map den
  | [], ys => by cases ys <;> simp [eqs]
  | x :: xs, ys => by
    cases ys with
    | nil => simp [eqs]
    | cons y ys => simp [eqs, eq_iff x y, eqs_iff xs ys]
theorem eqTree_iff : ∀ (t : Tree Ob) (ys rest : List Ob),
    eqTree t ys = some rest ↔ ∃ ps, ys = ps ++ rest ∧ ps.map den = t.toList.map fun c => (ofCell c).den
  | .leaf, ys, rest => by simp [eqTree, Tree.toList, Tree.into]
  | .node n l k x r, ys, rest => by
    have split : (Tree.node n l k x r).toList = l.toList ++ (k, x) :: r.toList := by
      have := Tree.into_eq l ((k, x) :: r.into [])
      simp [Tree.toList, Tree.into, this]
    have hl := eqTree_iff l ys
    rw [split, List.map_append, List.map_cons]
    constructor
    · intro h
      rw [eqTree] at h
      split at h
      · rename_i y more e
        obtain ⟨ps, hp, hq⟩ := (hl _).1 e
        split at h
        · rename_i c j z e'
          split at h
          · rename_i e''
            simp only [Bool.and_eq_true, beq_iff_eq] at e''
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := e''
            obtain ⟨qs, hp', hq'⟩ := (eqTree_iff r more rest).1 h
            refine ⟨ps ++ y :: qs, by simp [hp, hp'], ?_⟩
            have hy : y.den = (ofCell (k, x)).den := by
              rw [ofCell, show (Ob.list [Ob.text "CELL", ofAtom k, x]).den = _ from den_ofList _, den_eq_seq]
              refine ⟨?_, ?_⟩
              · cases y <;> simp_all [items, atomic]
              · rw [e']
                simp [(den_atom_iff c _).2 ⟨h1, h2⟩, (den_atom_iff j _).2 ⟨h3, h4⟩, den_ofAtom, den, ← (eq_iff x z).1 h5]
            simp [hq, hq', hy]
          · simp at h
        · simp at h
      · simp at h
    · rintro ⟨ps, hp, hq⟩
      obtain ⟨p1, p2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hq
      obtain ⟨y, qs, rfl, h3, h4⟩ := List.map_eq_cons_iff.1 h2
      have e : eqTree l ys = some (y :: (qs ++ rest)) := (hl _).2 ⟨p1, by simp [hp], h1⟩
      rw [eqTree, e]
      rw [ofCell, show (Ob.list [Ob.text "CELL", ofAtom k, x]).den = _ from den_ofList _, den_eq_seq] at h3
      obtain ⟨-, h3⟩ := h3
      obtain ⟨c, u, e1, hc, hu⟩ := List.map_eq_cons_iff.1 h3
      obtain ⟨j, v, e2, hj, hv⟩ := List.map_eq_cons_iff.1 hu
      obtain ⟨z, w, e3, hz, hw⟩ := List.map_eq_cons_iff.1 hv
      have e4 : w = [] := by simpa using hw
      subst e4 e3 e2
      simp only [e1]
      have hc' := (den_atom_iff c "CELL").1 (by rw [hc]; simp [den])
      have hj' := (den_atom_iff j (ofAtom k).shown).1 (by rw [hj, den_ofAtom])
      have hz' := (eq_iff x z).2 hz.symm
      simp only [hc', hj', hz', beq_self_eq_true, Bool.and_self, if_true]
      exact (eqTree_iff r _ _).2 ⟨qs, rfl, h4⟩
end

@[simp] theorem beq_iff (x y : Ob) : (x == y) = true ↔ x.den = y.den := eq_iff x y
theorem same_iff (x y : Ob) : same x y = true ↔ x.den = y.den := eq_iff x y
theorem is_iff (x : Ob) (s : String) : x.is s = true ↔ x.den = .atom s := by simp [is, same_iff]

end Ob
end Ast
