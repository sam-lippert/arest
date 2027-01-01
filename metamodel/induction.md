# Induction

<!--
## Description
Vocabulary for the induce Func. The engine's search loop
populates Hypothesis Candidate facts; ranking is AUTOMATED and domain-
agnostic (forward-chain COVERAGE of the observed facts (the gate) plus
SIMPLICITY/MDL [fewest hidden facts; Occam/Solomonoff]) NOT hand-
declared per-app. Per Halpin, rulemaking is itself automatable, so the
ranking meta-rule is INDUCED (CSDP applied at the meta level), the
inductive complement of deduction, not a user knob. A Scoring Rule, when
present, is a derived/induced fact, never a hand-tuned per-domain heuristic.
Prop 3 (prop:derive): induce is a ρ-application over P that returns
candidate populations as facts in P. The induction posture is Codd 1970
§2.3 itself: a system "might, over a period of time, make attempts to
induce the redundancies, but such attempts would be fallible" — hence
candidates plus a judge, never silent adoption. Note: induce has no
section of its own in the paper and no "§3 + Theorem 4" citation applies;
it rides Prop 3's licence and Codd's posture.
-->

## Entity Types
Hypothesis Candidate is an entity type.
Hypothesis Candidate is a subtype of Object Type Instance.
Scoring Rule is an entity type.
Scoring Rule is a subtype of Function.

## Value Types
Confidence Score is a value type.
  The data type of Confidence Score is decimal.

## Fact Types
### Hypothesis Candidate
Hypothesis Candidate has Confidence Score.
  Each Hypothesis Candidate has at most one Confidence Score.

Hypothesis Candidate explains Fact.
  Each Hypothesis Candidate, Fact combination occurs at most once in the population of Hypothesis Candidate explains Fact.
Hypothesis Candidate has hidden- Fact.
  Each Hypothesis Candidate, Fact combination occurs at most once in the population of Hypothesis Candidate has hidden- Fact.

### Scoring Rule
Recipe Text is a value type.
  The data type of Recipe Text is text.
Hypothesis Candidate targets Fact Type.
  Each Hypothesis Candidate targets exactly one Fact Type.
Hypothesis Candidate has Recipe Text.
  Each Hypothesis Candidate has exactly one Recipe Text.
For each Fact Type and Recipe Text, at most one Hypothesis Candidate targets that Fact Type and has that Recipe Text.
  <!-- A candidate is its target and its recipe (AREST, Proposition 3), and the external uniqueness says so. The preferred
       identifier stays Function(.id), since a subtype has the reference scheme of its root (Halpin 6.7), so the two
       together give each candidate one id and no two candidates one content. -->

Scoring Rule applies to Hypothesis Candidate.
  Each Scoring Rule, Hypothesis Candidate combination occurs at most once in the population of Scoring Rule applies to Hypothesis Candidate.

## Instance Facts

<!-- In the organizations vocabulary: Domain 'induction' has Access 'public'. -->
Domain 'induction' has Description 'Operational vocabulary the induce Func populates and consumes. Hypothesis Candidate per candidate population, Confidence Score per candidate, Scoring Rule per ranking heuristic. Prop 3 (prop:derive) + Codd 1970 §2.3.'.
