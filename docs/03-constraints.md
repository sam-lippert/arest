# 03 · Constraints

Constraints are the facts your data must satisfy. arest supports seventeen constraint kinds from ORM 2, every one of which compiles to the same shape: a restriction `Filter(p) : P` over the population. When the restriction produces a non-empty set, you have a violation, and the compiler returns the original reading as the error message.

## Alethic vs deontic

Every constraint carries a modality.

An **alethic** constraint is a rule the data must satisfy. Violations reject the command outright. These are your business invariants, meaning the ones where the bad state should not exist even for a moment.

```forml2
Each Order was placed by exactly one Customer.
```

A **deontic** constraint is a rule the data *ought* to satisfy. Violations warn but do not reject. The command proceeds and the violation is recorded in the response and in the audit trail.

```forml2
It is obligatory that each Order ships within 48 hours of being Placed.
```

Prefer alethic when you can. Reach for deontic only when you know exceptions will happen and you need to log rather than block.

## Cardinality family

Six constraint kinds check whether a count falls within bounds `[k, m]`.

### Uniqueness (UC)

At most one value on the constrained side.

```forml2
Each Order was placed by exactly one Customer.
Each Order has at most one Amount.
```

`exactly one` means UC + MC (one and only one). `at most one` means UC only (zero or one).

Compound uniqueness applies when the combination of two roles is unique, though neither role alone is:

```forml2
Each Employee earns at most one Salary in each Year.
```

A role no uniqueness constrains may be said as a possibility, as Halpin and Curland verbalize it. The sentence
constrains nothing: it states that the fact type is many-to-many there, and each clause says a role "more than one".

```forml2
It is possible that some Function yields more than one Fact Type and that more than one Function yields the same Fact Type.
It is possible that for some Domain1, more than one Domain2 uses that Domain1.
```

The second form is a ring fact type's, where "the same" would not say which role is meant.

### Mandatory (MC)

At least one value required.

```forml2
Each Order has some Amount.
Each Order was placed by some Customer.
```

### Frequency (FC)

Bounded counts.

```forml2
Each Order has at least 2 and at most 5 Line Items.
```

### Exclusive-or (XO)

Exactly one of several unary fact types holds.

```forml2
User is active or User is banned, but not both.
```

### Inclusive-or / Disjunctive-mandatory (OR)

At least one of several fact types holds.

```forml2
For each Person, some Person has Email or some Person has Phone.
```

### Exclusion (XC)

No overlap between two or more sets.

```forml2
No Employee is a Contractor.
```

## Membership family

Nine constraint kinds check whether a tuple exists (or is absent) in a target set.

### Subset (SS)

One fact type's extension is included in another's.

```forml2
If some Event caused some Transition in some State Machine then that Event is of some Event Type where that Transition is triggered by that Event Type.
```

The compiler detects the conditional `if ... then ...` and generates a subset check that scans every antecedent tuple against the consequent set.

### Equality (EQ)

Two fact types have identical extensions.

```forml2
Person is registered iff Person has verified Email and Person accepted Terms.
```

`iff` compiles to a two-way subset: every LHS tuple must be in RHS and vice versa.

### Irreflexive (IR)

Irreflexive constraints forbid self-reference. They are a form of ring constraint, which applies when both roles are played by the same noun.

```forml2
No Person is a parent of itself.
Person is a parent of Person is irreflexive.
```

The two sentences say the same constraint, the first as Halpin and NORMA verbalize it, the second by its kind.

### Asymmetric (AS)

If `xRy` then not `yRx`.

```forml2
If Person1 is a parent of Person2 then it is impossible that Person2 is a parent of Person1.
```

### Antisymmetric (AT)

`xRy ∧ yRx → x = y`.

```forml2
If Person1 is older than Person2 and Person2 is older than Person1 then Person1 and Person2 are the same Person.
```

Implies irreflexivity is acceptable only for trivially-equal pairs.

### Symmetric (SY)

`xRy → yRx`. Declare and let the derivation chain fill in reverse edges if needed.

```forml2
If Person1 is a sibling of Person2 then Person2 is a sibling of Person1.
```

### Intransitive (IT)

No transitive closure. Used rarely, but exists.

```forml2
If Person1 is a parent of Person2 and Person2 is a parent of Person3 then it is impossible that Person1 is a parent of Person3.
```

### Transitive (TR)

`xRy ∧ yRz → xRz`.

```forml2
If Region1 contains Region2 and Region2 contains Region3 then Region1 contains Region3.
```

When declared with `iff`, the derivation engine fills in the transitive edges.

### Acyclic (AC)

No cycles in the relation, of any depth.

```forml2
No App may cycle back to itself via one or more traversals through App extends App.
```

### Value constraint

Constrain a value to a fixed set.

```forml2
The possible values of Severity are 'error', 'warning', 'info'.
```

Declared implicitly when you give a value type its possible values.

### Value comparison (VC)

Compare two values that a join path reaches, as NORMA's value comparison constraint does. The path is the
antecedent and the consequent's atoms that bind the compared values; the comparison follows `where`, each value
named with its subscript.

```forml2
If some Failure occurred right after some Violation then that Violation occurred at some Timestamp1 and that Failure occurred at some Timestamp2 where that Timestamp1 is before that Timestamp2.
```

Each row of the path whose two values are known must compare as the sentence says; a row that lacks one of them
breaks nothing. The comparison verbs are `is before`, `is after`, `is less than`, `is greater than`, `is more than`,
`is at most` and `is at least`, among others.

A value is compared with a literal by saying the literal alone. It is a value of the noun compared, so these three rules
are one:

```forml2
* Order is large iff that Order has some Item Count where that Item Count is at least 5.
* Order is large iff that Order has some Item Count that is at least 5.
* Order is large iff that Order has some Item Count where that Item Count is at least Item Count 5.
```

## Textual / deontic keyword constraints

For deontic text constraints, which are rules over free-form text, the OWA path looks for keyword co-occurrence and fires when more than half the keywords are present. Use this sparingly:

```forml2
It is forbidden that a response contains hate, violence, or slur.
```

This produces a `Filter(Gt(Length(matched), threshold))` restriction over any response-shaped fact. See [derivation rules](05-derivation-rules.md) for more on how the compiler builds these predicates.

## Violation messages

When a constraint fires, the response includes the original reading as the error. This is Corollary: Verbalization, which states that `compile⁻¹(c) = reading` by the injectivity of parse and compile.

```json
{
  "rejected": true,
  "violations": [
    {
      "constraint_id": "c4",
      "reading": "Each Order was placed by exactly one Customer.",
      "modality": "Alethic",
      "detail": { ... }
    }
  ]
}
```

Your agent or UI can feed this text straight back to the user. No error-code lookup, no separate message catalog.

## What's next

Constraints catch bad data. [State machines](04-state-machines.md) tell your entities how to change over time.
