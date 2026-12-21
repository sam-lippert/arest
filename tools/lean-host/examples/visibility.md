# When is a control visible?

> The five unquoted sentences are FORML readings. The first states the theorem.
> The other four prove it by substitution. The reader can infer the first from
> the others in any order. The quoted notes explain the bindings and the Lean
> proofs of the four steps. They are outside the input to the parser.

## Theorem

> For every Design, Population, Request and Control, use the same four
> objects throughout. Request fixes the caller, requested instance identifier,
> machine, pane mode, layout profile, width and measurement function.
> Population is the supplied list of facts. The view is generated for this
> request. No prior assumption about the width or the existence of the
> requested instance is needed.

Control is visible in the view generated for Request under Design over Population
if and only if Request names a caller who may read Population and
Control is admissible for the caller at the instance specified by Request under Design over Population.

## Proof

### Visibility and placement

Control is visible in the view generated for Request under Design over Population
if and only if Control occurs in a row of the view generated for Request under Design over Population.

> Visibility requires both the control's region in the view and the control in
> a row. A stack presents resources, then instances, then detail with actions.
> A split presentation groups resources with instances and detail with actions.
> These exhaust the cases for the region condition.

| Pane mode | Kind of control | Required region | Where it occurs |
| --- | --- | --- | --- |
| Stack | Relational | Detail | Third pane |
| Stack | Transition | Actions | Third pane |
| Split | Relational | Detail | Second pane |
| Split | Transition | Actions | Second pane |

> In all four cases the region is present, so a row suffices. Conversely,
> visibility requires a row. For an arbitrary proposed view the first
> implication could fail if the region were missing.

### Placement and the offer

Control occurs in a row of the view generated for Request under Design over Population
if and only if Control is offered in response to Request under Design over Population.

> Placing an empty list produces no rows. For a nonempty list, placement
> makes the first control the item of the first row and places the remaining
> controls starting one row pitch lower. By induction for every starting
> position, reading the remaining items gives exactly those remaining
> controls. Prepending the first item recovers the offered list, including
> order and repetitions. Membership therefore agrees in both directions.
> This argument does not assert that the rows fit the available width.

### The read decision

Control is offered in response to Request under Design over Population
if and only if Request names a caller who may read Population and
Control is among the links for Request under Design over Population.

> If the caller may not read, the offered list is empty and the conjunction
> is false. If the caller may read, the offered list is the list of links
> and the conjunction reduces to membership in that same list.
>
> Here the read test is the one in [Grant.lean](../LambdaHost/Core/Grant.lean).
> With no designation of an authorization fact type, every caller may read.
> Otherwise the caller identifier must be nonempty and a designated fact
> type must contain the ordered pair of that identifier and GET.

### Links and admissibility

Control is among the links for Request under Design over Population
if and only if Control is admissible for the caller at the instance specified by Request under Design over Population.

> The list combines transition links and relational links. Their constructors
> are distinct. A transition can occur only in the first part and a relational
> control only in the second. Both require the instance to be held.
>
> **Transition.** If the instance has no current status in the projected
> population, there are no transition links. Otherwise the procedure takes
> labels of transitions whose source is that status and retains those the
> caller is authorized to perform. Each retained label has such a transition
> as its witness. Conversely any witnessing transition contributes its label
> and authorization keeps it. This is a statement about labels.
>
> **Relational control.** The caller must be authorized to read. For every
> declared binary fact type with a resolved key, consider each role whose
> player is a type of the instance. The table gives the controls for that
> fact type and role. Each listed control has that role as its witness.
> Every witness is visited by enumerating both roles of every such fact type.

| Uniqueness spans this role alone | Uniqueness spans the other role alone | Controls |
| --- | --- | --- |
| Yes | No | Peer |
| No | Yes | Child and collection |
| Yes | Yes | Peer, child and collection |
| No | No | Collection |

> Substituting the second equivalence into the first replaces row membership
> with the offer. The third replaces the offer with read permission and link
> membership. The fourth replaces just link membership with admissibility.
> All four substitutions preserve both directions.

## Scope of the result

> [The original proof](../LambdaHost/Core/Surface.lean) and
> [the proof from the readings](../LambdaHost/Core/VisibilityProof.lean)
> establish the same visibility proposition. Its read test differs in scope
> from [the reviewed authorization reading](../../../metamodel/security.md),
> which relates User, Permission and Function. The theorem does not establish
> equivalence to the [served route policy](../LambdaHost/Core/NavPolicy.lean),
> successful execution of a guarded transition, or native rendering.
