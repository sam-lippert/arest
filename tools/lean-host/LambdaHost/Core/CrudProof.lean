import LambdaHost.Core.Crud
import LambdaHost.Core.FrameBindings

/-! Authorizing a resource and deciding a proposed population are distinct.
The former determines the controls. A valid submission is still subject to
the latter, including derivations and machine constraints. -/
namespace Core.CrudProof
open Serve Serve.Frames Serve.Frames.Binding

inductive Operation where
  | list | read | create | update | delete
  deriving DecidableEq

inductive Context where
  | collection | «prefix» | item | fact
  deriving DecidableEq

structure Access where
  unrestricted : Bool
  grant : Operation → Bool
  listRestricted : Bool

structure Surface where
  context : Context
  existsNow : Bool
  inputs : Bool
  reference : Bool
  complete : Bool
  dependent : Bool

def memberView (v : Surface) := v.context == .item || v.context == .fact

def permits (a : Access) (op : Operation) : Bool :=
  a.unrestricted || a.grant op ||
    (op == .list && !a.listRestricted && a.grant .read)

def enable (a : Access) (v : Surface) : Operation → Bool
  | .list => v.existsNow && !memberView v && permits a .list
  | .read => v.existsNow && memberView v && permits a .read
  | .create => v.existsNow && v.context == .collection && permits a .list &&
      permits a .read && permits a .create && (v.inputs || v.reference)
  | .update => v.existsNow && memberView v && permits a .read && permits a .update && v.inputs
  | .delete => v.existsNow && memberView v && permits a .read && permits a .delete &&
      v.complete && !v.dependent

def visible (a : Access) (v : Surface) :=
  [.list, .read, .create, .update, .delete].filter (enable a v)

/-- A table grant cannot authorize a reserved field. A non-independent
creation requires a role. An update can touch only its projected inputs.
A deletion requires complete visibility and no outside dependencies. -/
def admissible (a : Access) (v : Surface) (op : Operation) : Prop :=
  let may := fun k => a.unrestricted = true ∨ a.grant k = true
  let enumerate := may .list ∨ (a.listRestricted = false ∧ a.grant .read = true)
  let leaf := v.context = .item ∨ v.context = .fact
  v.existsNow = true ∧
    match op with
    | .list => ¬leaf ∧ enumerate
    | .read => leaf ∧ may .read
    | .create => v.context = .collection ∧ enumerate ∧ may .read ∧ may .create ∧
        (v.inputs = true ∨ v.reference = true)
    | .update => leaf ∧ may .read ∧ may .update ∧ v.inputs = true
    | .delete => leaf ∧ may .read ∧ may .delete ∧ v.complete = true ∧ v.dependent = false

theorem exactMenu (a : Access) (v : Surface) (op : Operation) :
    op ∈ visible a v ↔ admissible a v op := by
  cases op <;> simp [visible, enable, permits, memberView, admissible, and_assoc, or_assoc]

structure Address where
  path : List String
  operation : String
  witness : List (String × String)
  deriving DecidableEq

def pair (kv : String × String) := Obj.q [.a kv.1, .a kv.2]
def Address.wire (a : Address) :=
  Obj.q [.a "submit", row a.path, .a a.operation, .q (a.witness.map pair)]

structure Offer where
  address : Address
  title : String
  fields : List Obj
  confirmation : String
  extras : List Obj := []

def Offer.wire (o : Offer) :=
  Obj.q (prop "operation" (.a o.address.operation) :: prop "title" (.a o.title) ::
    prop "submit" o.address.wire :: prop "fields" (.q o.fields) :: prop "confirmation" (.a o.confirmation) :: o.extras)

private theorem witnessEq (xs ys : List (String × String)) :
    Obj.beq.beqList (xs.map pair) (ys.map pair) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Obj.beq.beqList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Obj.beq.beqList]
    | cons y ys =>
      simp only [List.map_cons, Obj.beq.beqList, Bool.and_eq_true, ih, List.cons.injEq]
      simp [pair, Obj.beq, Obj.beq.beqList, Prod.ext_iff]

theorem addressEq (a b : Address) :
    Obj.beq a.wire b.wire = true ↔ a = b := by
  cases a
  cases b
  simp only [Address.wire, Obj.beq, Obj.beq.beqList, Bool.and_eq_true, witnessEq,
    beq_rows, beq_iff_eq, Address.mk.injEq, true_and, and_true]

/-- Execute the actual lambda address filter for an arbitrary sequence
of fresh offers, preserving even duplicates for ambiguity detection. -/
theorem exactMatches (a : Address) (xs : List Offer) :
    evF Crud.matching (.q [a.wire, .q (xs.map Offer.wire)]) =
      some (.q ((xs.filter fun o => decide (a = o.address)).map Offer.wire)) := by
  let entry := fun o : Offer => Obj.q [a.wire, o.wire]
  have run (o : Offer) : evF Crud.sameAddress (entry o) =
      some (tv (Obj.beq a.wire o.address.wire)) := rfl
  have total : ∀ y ∈ xs.map entry, (evF Crud.sameAddress y).isSome := by
    intro y hy
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hy
    rw [run]; rfl
  have selected : (xs.map entry).filter (fun y => holds (evF Crud.sameAddress y)) =
      (xs.filter fun o => decide (a = o.address)).map entry := by
    rw [List.filter_map]
    congr 2
    funext o
    simp only [Function.comp_apply, run, holds_tv]
    exact Bool.eq_iff_iff.mpr (by simp [addressEq])
  change evF (.comp (.alpha (.sel 2)) (.comp (.filter Crud.sameAddress) (.prim "distl")))
    (.q [a.wire, .q (xs.map Offer.wire)]) = _
  rw [evF_comp, evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map]
  change (evF (.filter Crud.sameAddress) (.q (xs.map entry))).bind (evF (.alpha (.sel 2))) = _
  rw [evF_filter _ _ total, selected, Option.bind_some, evF_alpha,
    mapM_map_some _ entry Offer.wire _ (fun _ _ => rfl)]
  rfl

structure Field where
  key : String
  label : String
  initial : String
  required : Bool

def Field.wire (f : Field) := Obj.q [.a f.key,.a f.label,.a f.initial,tv f.required]

def snapshot (fs : List Field) := fs.map fun f => (f.key, f.initial)

def rendered (op title confirmation : String) (path : List String) (fs : List Field) : Offer :=
  ⟨⟨path,op,snapshot fs⟩,title,if op == "delete" then [] else fs.map Field.wire,confirmation,[]⟩

theorem bindsSnapshot (op title confirmation : String) (path : List String) (fs : List Field) :
    evF (Crud.command op title confirmation) (.q [row path,.q (fs.map Field.wire)]) =
      some (rendered op title confirmation path fs).wire := by
  let take := Form.pair (.sel 1) (.sel 3)
  have h : evF (.alpha take) (.q (fs.map Field.wire)) = some (.q ((snapshot fs).map pair)) := by
    rw [evF_alpha, mapM_map_some _ Field.wire (fun f => pair (f.key,f.initial)) fs (fun _ _ => rfl)]
    simp [snapshot]
  rw [Crud.command, evF_comp, evF_pair, evF_comp, evF_sel, evF_prim, prim_id]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  rw [h, Option.bind_some, Option.bind_some]
  cases e : op == "delete" <;> simp only [Crud.assemble, rendered, e, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

theorem keysAgree (fs : List Field) (input : List (String × String)) :
    evF Crud.sameKeys (.q [.q (fs.map Field.wire), .q (input.map pair)]) =
      some (tv (input.map Prod.fst == fs.map Field.key)) := by
  have key (α : Type) (xs : List α) (g : α → Obj) (k : α → String)
      (h : ∀ x, evF (.sel 1) (g x) = some (.a (k x))) :
      evF (.alpha (.sel 1)) (.q (xs.map g)) = some (row (xs.map k)) := by
    rw [evF_alpha, mapM_map_some _ g (Obj.a ∘ k) xs (fun x _ => h x)]
    simp [row]
  change evF (.comp (.prim "eq") (.pair (.comp (.alpha (.sel 1)) (.sel 2))
    (.comp (.alpha (.sel 1)) (.sel 1)))) _ = _
  rw [evF_comp, evF_pair, evF_comp, evF_sel, evF_comp, evF_sel]
  simp only [Nat.sub_self, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
    key _ input pair Prod.fst (fun _ => rfl), key _ fs Field.wire Field.key (fun _ => rfl)]
  rw [evF_prim, prim_eq, beq_rows]

/-- A pending draft survives a refresh only while its complete command
is still present. A changed witness requires review and cannot silently
select a replacement. Withdrawal clears the target. -/
inductive Draft where
  | absent
  | current (a : Address)
  | review (a : Address)
  deriving DecidableEq

def refresh (old : Address) (now : Option Address) : Draft :=
  match now with
  | none => .absent
  | some a => if old = a then .current a else .review a

/-- Equality is tested after projection. Two different populations with
the same authorized representation produce no invalidation. -/
def invalidate {α : Type} [DecidableEq α] (before after : Option α) :=
  decide (before ≠ after)

structure Correct : Prop where
  menu : ∀ a v op, op ∈ visible a v ↔ admissible a v op
  issued : ∀ read write usable yes no input,
    evF (Crud.gate (.const (tv read)) (.const (tv write)) (.const (tv usable)) yes no) input =
      evF (if read && write && usable then yes else no) input
  design : ∀ (o : Offer) props,
    evF Crud.decorate (.q [o.wire, props]) =
      some ({o with extras := o.extras ++ [prop "design" props]} : Offer).wire
  fieldGate : ∀ unrestricted r rr w wr input,
    evF (Crud.fieldGate (.const (tv unrestricted)) (.const (tv r)) (.const (tv rr))
      (.const (tv w)) (.const (tv wr))) input = some (tv (unrestricted || ((!rr || r) && (!wr || w))))
  snapshot : ∀ op title confirmation path (fs : List Field),
    evF (Crud.command op title confirmation) (.q [row path,.q (fs.map Field.wire)]) =
      some (rendered op title confirmation path fs).wire
  refreshGate : ∀ old now a, refresh old now = .current a ↔ old = a ∧ now = some a
  invalidation : ∀ {α : Type} [DecidableEq α] (view : List Fact → Option α) old new,
    invalidate (view old) (view new) = true ↔ view old ≠ view new
  address : ∀ a (xs : List Offer), evF Crud.matching (.q [Address.wire a,.q (xs.map Offer.wire)]) =
    some (.q ((xs.filter fun o => decide (a = o.address)).map Offer.wire))
  unique : ∀ request xs yes no, evF (Crud.uniqueOffer yes no) (.q [request,.q xs]) =
    evF (if xs.length = 1 then yes else no) (.q [request,.q xs])
  keys : ∀ (fs : List Field) (input : List (String × String)), evF Crud.sameKeys (.q [.q (fs.map Field.wire), .q (input.map pair)]) =
    some (tv (input.map Prod.fst == fs.map Field.key))
  roles : ∀ k id v,
    evF Crud.tuple (row [k,id,v,"forward"]) = some (row [k,id,v]) ∧
    evF Crud.tuple (row [k,id,v,"reverse"]) = some (row [k,v,id]) ∧
    evF Crud.tuple (row [k,id,v,"flag"]) = some (row [k,id])
  field : ∀ (f : Field) group op caption,
    evF (editFieldFor (.const caption)) (.q [.q [group,op],f.wire]) = some (.q [
      .q [.a "label", .q [prop "Text" caption]],
      .q [.a "textbox", .q [prop "Label" (.a f.label), prop "Text" (.a f.initial),
        prop "Required" (tv f.required), prop "SubmitKey" (.a f.key),
        prop "SubmitGroup" group, prop "Operation" op]]])
  button : ∀ (o : Offer) group, evF (editButtonFor (.const group)) o.wire = some (.q [
    .a "button", .q [prop "Title" (.a o.title), prop "Action" (.a "Submit"),
      prop "Operation" (.a o.address.operation), prop "SubmitGroup" group,
      prop "ConfirmationText" (.a o.confirmation), prop "NavigationLink" (.q [o.address.wire])]])

theorem correct : Correct where
  menu := exactMenu
  issued := by
    intro r w u yes no input
    cases r <;> cases w <;> cases u <;> rfl
  design := fun o props => rfl
  fieldGate := by
    intro u r rr w wr input
    cases u <;> cases r <;> cases rr <;> cases w <;> cases wr <;> rfl
  snapshot := bindsSnapshot
  refreshGate := by
    intro old now a
    cases now with
    | none => simp [refresh]
    | some b => by_cases h : old = b <;> simp [refresh, h] <;> grind
  invalidation := by intros; simp [invalidate]
  address := exactMatches
  unique := by
    intro request xs yes no
    change evF (.cond (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 2))
      (.const (.n 1)))) yes no) (.q [request,.q xs]) = _
    have h : evF (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n 1))))
        (.q [request,.q xs]) = some (tv (xs.length == 1)) := rfl
    cases e : xs.length == 1 <;> rw [e] at h
    · rw [evF_cond_F _ _ _ _ h, ite_eq_right (by simpa using e)]
    · rw [evF_cond_T _ _ _ _ h, ite_eq_left (by simpa using e)]
  keys := keysAgree
  roles := fun _ _ _ => ⟨rfl,rfl,rfl⟩
  field := fun _ _ _ _ => rfl
  button := fun _ _ => rfl

end Core.CrudProof
