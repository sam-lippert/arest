import LambdaHost.Core.Sql
import LambdaHost.Core.Aggregate
/-
A QUERY ANSWERED BY THE CORE'S FORMS OVER THE STORE. A client writes a query as the query verb's Description says
(Function 'query'): a fact type's name, or a list whose first member names a form and whose sources are queries in
turn, a column counted from 1. The forms here answer one over a database: the fact types it names are read (namesF,
then Sql.loadF) into a table keyed by name, and the query is evaluated over that table, each node's sources first, by a
form of bounded depth (evalF d) that answers nothing for a query nested deeper than d, for a form it does not hold, or
for a column past the sixteenth.

The forms held: sel, starts, contains, cmp, startscol, containscol, proj, pairwith, flat, join, joinon, minus, count,
sum, min and max. A join keys its second source's rows by their first column (theta:keyed) and a joinon by the column
its first pair names, so each row of the first source finds its partners by key rather than by a pass over the second;
minus finds a row's equals among the rows that share its first value, and an aggregate a group's rows by its key. cmp,
min and max order two values as a rule's comparison does (Compare.holdsF: as decimal numbers where both are numerals,
as text otherwise); count writes each group's size as text (ntoa), and sum folds its values by lambda's addition as an
aggregate rule does (Agg.sumF). starts and contains ask a text of another by their characters: cp is a prefix of cv
where cv is cp followed by cv after as many characters as cp has, dropped by powers of two, and ct stands in cv where
some tail of cv that begins with ct's first character starts with ct; an empty text is asked of no value, and a
text of 2^20 characters or more is not found. calc is not held: its difference, product and quotient are lambda's, and
the core is not given them.
-/
namespace Core.Ask

/-- The columns a client may name: the first 16. -/
def K : Nat := 16

/-- ⟨column, row⟩ to the row's value at the column, counted from 1, for the first k columns; nothing past them. A
column is a number, or its numeral as text. -/
def colF : Nat → Form
  | 0 => .sel 0
  | k + 1 => .cond (.comp (.prim "member") (.pair (.sel 1) (.const (.q [.n (k + 1), .a (toString (k + 1))]))))
      (.comp (.sel (k + 1)) (.sel 2)) (colF k)

/-- Over ⟨⟨a, b⟩, c⟩: ⟨a, c⟩ and ⟨b, c⟩, the shapes colF takes. -/
def firstOf : Form := .pair (.comp (.sel 1) (.sel 1)) (.sel 2)
def secondOf : Form := .pair (.comp (.sel 2) (.sel 1)) (.sel 2)

/-- ⟨⟨column, value⟩, rows⟩ to the rows whose value at the column, with the value, holds of p. -/
def withValF (p : Form) : Form :=
  .comp (.alpha (.sel 2)) (.comp (.filter (.comp p (.pair (.comp (colF K) firstOf) (.comp (.sel 2) (.sel 1)))))
    (.prim "distl"))

/-- ⟨⟨i, j⟩, rows⟩ to the rows whose values at columns i and j hold of p. -/
def withColF (p : Form) : Form :=
  .comp (.alpha (.sel 2)) (.comp (.filter (.comp p (.pair (.comp (colF K) firstOf) (.comp (colF K) secondOf))))
    (.prim "distl"))

/-- A list to its tails, longest first, down to the empty list: Backus's insert over its members and then the tails of
the empty list. -/
def tailsF : Form :=
  .comp (.insert (.comp (.prim "apndl") (.pair (.comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))
    (.sel 2)))) (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [.q [.q []]]))))

/-- Over ⟨⟨k, c⟩, list⟩: where c + p is at most k, ⟨⟨k, c + p⟩, the list after its first p members⟩; else the same. -/
def dropStepF (p : Nat) : Form :=
  .cond (.comp (.prim "gt") (.pair (.comp (.prim "+") (.pair (.comp (.sel 2) (.sel 1)) (.const (.n p))))
      (.comp (.sel 1) (.sel 1))))
    (.prim "id")
    (.pair (.pair (.comp (.sel 1) (.sel 1)) (.comp (.prim "+") (.pair (.comp (.sel 2) (.sel 1)) (.const (.n p)))))
      (.comp (.iter p (.prim "tl")) (.sel 2)))

/-- ⟨k, list⟩ to the list after its first k members, dropped by the powers of two below 2^b, the largest first, each
where it fits: for k below 2^b and at most the list's length. -/
def dropBitsF (b : Nat) : Form :=
  .comp (.sel 2) (.comp (((List.range b).map (2 ^ ·)).foldl (fun f p => .comp f (dropStepF p)) (.prim "id"))
    (.pair (.pair (.sel 1) (.const (.n 0))) (.sel 2)))

/-- ⟨k, list⟩ to the list after its first k members, for k below 2^20 and at most the list's length: by four powers
of two below 16, eight below 256, twenty past it. -/
def dropF : Form :=
  .cond (.comp (.prim "gt") (.pair (.const (.n 16)) (.sel 1))) (dropBitsF 4)
    (.cond (.comp (.prim "gt") (.pair (.const (.n 256)) (.sel 1))) (dropBitsF 8) (dropBitsF 20))

/-- ⟨cv, cp⟩, two lists: whether cp is a prefix of cv, which is whether cp is at most as long as cv and cv is cp
followed by cv after as many members as cp has. -/
def prefixF : Form :=
  .cond (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 2)) (.comp (.prim "length") (.sel 1)))) (.const F)
    (.comp (.prim "eq") (.pair (.sel 1) (.comp (.prim "concat") (.pair (.sel 2)
      (.comp dropF (.pair (.comp (.prim "length") (.sel 2)) (.sel 1)))))))

/-- Over ⟨ct, w⟩: whether w is not empty and its first member is ct's. -/
def firstAgreesF : Form :=
  .cond (.comp (.prim "null") (.sel 2)) (.const F)
    (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 2)) (.comp (.sel 1) (.sel 1))))

/-- ⟨cv, ct⟩, two lists, ct not empty: whether ct stands somewhere in cv, which is whether some tail of cv whose first
member is ct's starts with ct. -/
def infixF : Form :=
  .comp (.prim "member") (.pair (.const T) (.comp (.alpha (.comp prefixF (.pair (.sel 2) (.sel 1))))
    (.comp (.filter firstAgreesF) (.comp (.prim "distl") (.pair (.sel 2) (.comp tailsF (.sel 1)))))))

/-- The keyed index of rows by their first value (theta:keyed). -/
def keyedF : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))

/-- ⟨v, t⟩, two texts: whether t is not empty and, as lists of characters, holds of v by p. -/
def textP (p : Form) : Form :=
  .cond (.comp (.prim "null") (.comp (.prim "chars") (.sel 2))) (.const F)
    (.comp p (.pair (.comp (.prim "chars") (.sel 1)) (.comp (.prim "chars") (.sel 2))))

/-- ⟨v, p⟩: whether v starts with p, which is not empty. -/
def startsP : Form := textP prefixF
/-- ⟨v, t⟩: whether t, which is not empty, stands somewhere in v. -/
def containsP : Form := textP infixF

/-- ⟨columns, row⟩ to the row's values at the columns, in their order. -/
def pickF : Form := .comp (.alpha (colF K)) (.prim "distr")

/-- ⟨columns, rows⟩ to each row's values at the columns, once each. -/
def projF : Form := .comp (.prim "dedup") (.comp (.alpha pickF) (.prim "distl"))

/-- ⟨value, rows⟩ to each row with the value after its last, once each. -/
def pairwithF : Form :=
  .comp (.prim "dedup") (.comp (.alpha (.comp (.prim "concat") (.pair (.sel 2) (listF [.sel 1])))) (.prim "distl"))

/-- Rows to each row with its first value, a list, spliced into its members, once each. -/
def flatF : Form := .comp (.prim "dedup") (.alpha (.comp (.prim "concat") (.pair (.sel 1) (.prim "tl"))))

/-- ⟨g, the index of H⟩ to g with each row h of H whose first value is g's second: g's values, then h's after its
first. -/
def joinOneF : Form :=
  .comp (.alpha (.comp (.prim "concat") (.pair (.sel 1) (.comp (.prim "tl") (.sel 2)))))
    (.comp (.prim "distl") (.pair (.sel 1) (.comp (.prim "theta:at_key") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))

/-- ⟨G, H⟩ to the rows a join makes: for each row g of G and h of H whose first value is g's second, g's values and
then h's after its first. -/
def joinF : Form :=
  .comp (.prim "concat") (.comp (.alpha joinOneF) (.comp (.prim "distr") (.pair (.sel 1) (.comp keyedF (.sel 2)))))

/-- ⟨⟨i, j⟩, ⟨l, r⟩⟩: whether l's value at column i is r's at column j. -/
def eqAtF : Form :=
  .comp (.prim "eq") (.pair (.comp (colF K) (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 1) (.sel 2))))
    (.comp (colF K) (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 2) (.sel 2)))))

/-- ⟨pairs, ⟨l, r⟩⟩: whether l and r agree on every pair ⟨i, j⟩, l's value at i being r's at j. -/
def agreeF : Form :=
  .comp (.prim "not") (.comp (.prim "member") (.pair (.const F)
    (.comp (.alpha eqAtF) (.comp (.prim "distr") (.pair (.sel 1) (.sel 2))))))

/-- ⟨⟨pairs, l⟩, rs⟩ to l's values and then r's, for each r of rs that agrees with l on every pair. -/
def withEachF : Form :=
  .comp (.alpha (.comp (.prim "concat") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
    (.comp (.filter (.comp agreeF (.pair (.comp (.sel 1) (.sel 1)) (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))
      (.prim "distl"))

/-- ⟨column, row⟩ to the row after its value at the column, so that keyedF keys it by that value. -/
def keyAtF : Form := .comp (.prim "apndl") (.pair (colF K) (.sel 2))

/-- Over ⟨pairs, ⟨L, R⟩⟩: the pairs, L and R. -/
def pairsOf : Form := .sel 1
def lOf : Form := .comp (.sel 1) (.sel 2)
def rOf : Form := .comp (.sel 2) (.sel 2)

/-- ⟨L, R⟩ to every row of L with every row of R, l's values and then r's. -/
def crossF : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.comp (.prim "concat") (.pair (.sel 1) (.sel 2))))
    (.prim "distl"))) (.prim "distr"))

/-- ⟨l, ⟨pairs, index⟩⟩, the index R's rows each after its value at the first pair's second column: l with each row
of R that agrees with it on every pair, found at l's value at the first pair's first column. -/
def joinonOneF : Form :=
  .comp withEachF (.pair (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))
    (.comp (.alpha (.prim "tl")) (.comp (.prim "theta:at_key") (.pair
      (.comp (colF K) (.pair (.comp (.sel 1) (.comp (.sel 1) (.comp (.sel 1) (.sel 2)))) (.sel 1)))
      (.comp (.sel 2) (.sel 2))))))

/-- ⟨pairs, ⟨L, R⟩⟩ to the rows a joinon makes, l's values and then r's for each l of L and r of R that agree on every
pair: R keyed by its value at the first pair's second column, so each l finds its partners at its value at the first
pair's first; with no pairs, every l with every r. -/
def joinonF : Form :=
  .cond (.comp (.prim "null") pairsOf) (.comp crossF (.pair lOf rOf))
    (.comp (.prim "concat") (.comp (.alpha joinonOneF) (.comp (.prim "distr") (.pair lOf (.pair pairsOf
      (.comp keyedF (.comp (.alpha keyAtF) (.comp (.prim "distl")
        (.pair (.comp (.sel 2) (.comp (.sel 1) pairsOf)) rOf)))))))))

/-- ⟨L, R⟩ to the rows of L that are not rows of R: each row of L sought among R's rows of its first value. -/
def minusF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1)
      (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))))))
    (.comp (.prim "distr") (.pair (.sel 1) (.comp keyedF (.sel 2)))))

/-- ⟨L, R⟩ to the rows of L, and then those of R that are not rows of L. -/
def unionF : Form := .comp (.prim "concat") (.pair (.sel 1) (.comp minusF (.pair (.sel 2) (.sel 1))))

/-- ⟨column, rows⟩ to each value at the column with the rows holding it, the rows keyed by that value. -/
def groupsF : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.alpha (.prim "tl")) (.comp (.prim "theta:at_key") (.pair (.sel 1) (.sel 2))))))
    (.comp (.prim "distr") (.pair (.comp (.prim "dedup") (.comp (.alpha (colF K)) (.prim "distl")))
      (.comp keyedF (.comp (.alpha keyAtF) (.prim "distl")))))

/-- ⟨column, rows⟩ to one row for each value at that column: the value and how many rows hold it, as text. -/
def countF : Form :=
  .comp (.alpha (listF [.sel 1, .comp (.prim "ntoa") (.comp (.prim "length") (.sel 2))])) groupsF

/-- ⟨column, ⟨k, rows⟩⟩ to the rows' values at the column. -/
def valsF : Form := .comp (.alpha (colF K)) (.comp (.prim "distl") (.pair (.sel 1) (.comp (.sel 2) (.sel 2))))

/-- ⟨⟨key column, over column⟩, rows⟩ to one row for each value at the key column: the value, and fold of the values
at the over column of the rows that hold it. -/
def foldF (fold : Form) : Form :=
  .comp (.alpha (listF [.comp (.sel 1) (.sel 2), .comp fold valsF]))
    (.comp (.prim "distl") (.pair (.comp (.sel 2) (.sel 1)) (.comp groupsF (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))))

/-- A node's form's name, and its member at a place. -/
def formOf : Form := .comp (.sel 1) (.sel 1)
def argF (k : Nat) : Form := .comp (.sel k) (.sel 1)
/-- The rows of a node's first and second sources, over ⟨node, ⟨rows, …⟩⟩. -/
def src1 : Form := .comp (.sel 1) (.sel 2)
def src2 : Form := .comp (.sel 2) (.sel 2)
/-- A node's third member and its first source's rows; its third and fourth and its first source's rows. -/
def oneArg : Form := .pair (argF 3) src1
def twoArgs : Form := .pair (.pair (argF 3) (argF 4)) src1

/-- Whether a node's form is the one named. -/
def isF (s : String) : Form := .comp (.prim "eq") (.pair formOf (.const (.a s)))

/-- A join's or joinon's rows, projected on its columns where the node names them at place k. -/
def projAtF (k : Nat) (f : Form) : Form :=
  .cond (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 1)) (.const (.n (k - 1))))) f
    (.comp projF (.pair (argF k) f))

/-- ⟨node, ⟨rows of each source⟩⟩ to the node's rows, by its form; nothing for a form not held. -/
def opF : Form :=
  .cond (isF "sel") (.comp (withValF (.prim "eq")) twoArgs) <|
  .cond (isF "starts") (.comp (withValF startsP) twoArgs) <|
  .cond (isF "contains") (.comp (withValF containsP) twoArgs) <|
  .cond (isF "cmp") (.comp (withColF (Compare.holdsF .lt)) twoArgs) <|
  .cond (isF "startscol") (.comp (withColF startsP) twoArgs) <|
  .cond (isF "containscol") (.comp (withColF containsP) twoArgs) <|
  .cond (isF "proj") (.comp projF oneArg) <|
  .cond (isF "pairwith") (.comp pairwithF oneArg) <|
  .cond (isF "flat") (.comp flatF src1) <|
  .cond (isF "join") (projAtF 4 (.comp (.prim "dedup") (.comp joinF (.pair src1 src2)))) <|
  .cond (isF "joinon") (projAtF 5 (.comp (.prim "dedup") (.comp joinonF (.pair (argF 4) (.pair src1 src2))))) <|
  .cond (isF "minus") (.comp minusF (.pair src1 src2)) <|
  .cond (isF "union") (.comp unionF (.pair src1 src2)) <|
  .cond (isF "count") (.comp countF oneArg) <|
  .cond (isF "sum") (.comp (foldF Agg.sumF) twoArgs) <|
  .cond (isF "avg") (.comp (foldF Agg.avgF) twoArgs) <|
  .cond (isF "min") (.comp (foldF Compare.minF) twoArgs) <|
  .cond (isF "max") (.comp (foldF Compare.maxF) twoArgs) (.sel 0)

/-- Over a node: whether its form has two sources. -/
def twoF : Form := .comp (.prim "member") (.pair (.sel 1) (.const (.q [.a "join", .a "joinon", .a "minus", .a "union"])))

/-- A node's sources: its second and third members where its form has two, else its second. -/
def srcsF : Form := .cond twoF (listF [.sel 2, .sel 3]) (listF [.sel 2])

/-- Over ⟨node, table⟩: whether the node is a fact type's name the table holds. -/
def isNameF : Form := .comp (.prim "theta:has_key") (.pair (.sel 1) (.sel 2))

/-- ⟨name, table⟩ to the rows the table holds of that fact type. -/
def rowsF : Form := .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key") (.pair (.sel 1) (.sel 2))))

/-- ⟨node, table⟩ to the node's rows over the table: a name's rows, or the node's form over its sources' rows, each
source evaluated in turn, to a depth d. -/
def evalF : Nat → Form
  | 0 => .cond isNameF rowsF (.sel 0)
  | d + 1 => .cond isNameF rowsF (.comp opF (.pair (.sel 1)
      (.comp (.alpha (evalF d)) (.comp (.prim "distr") (.pair (.comp srcsF (.sel 1)) (.sel 2))))))

/-- A node to the names of the fact types it reads, over the index of the store's fact types: a name the index holds,
or its sources' names, to a depth d. -/
def namesF (ix : Obj) : Nat → Form
  | 0 => .cond (.comp (.prim "theta:has_key") (.pair (.prim "id") (.const ix))) (listF [.prim "id"]) (.sel 0)
  | d + 1 => .cond (.comp (.prim "theta:has_key") (.pair (.prim "id") (.const ix))) (listF [.prim "id"])
      (.comp (.prim "concat") (.comp (.alpha (namesF ix d)) srcsF))

/-- The depth a query may nest to. -/
def depth : Nat := 12

/-- ⟨database, query⟩ to the query's rows over what the database holds, once each: the fact types it names read
(namesF, Sql.loadF) into a table keyed by name, and the query evaluated over it (evalF). -/
def evaluatedF (ix : Obj) : Form :=
  .comp (.prim "dedup") (.comp (evalF depth) (.pair (.sel 2) (.comp keyedF
    (.comp (Sql.loadF ix) (.pair (.sel 1) (.comp (.prim "dedup") (.comp (namesF ix depth) (.sel 2))))))))

/-- A query to the names in it that the index of the store's fact types lacks, to a depth d. -/
def strangersF (ix : Obj) : Nat → Form
  | 0 => .const (.q [])
  | d + 1 => .cond (.comp (.prim "theta:has_key") (.pair (.prim "id") (.const ix))) (.const (.q []))
      (.cond (.prim "atom") (listF [.prim "id"]) (.comp (.prim "concat") (.comp (.alpha (strangersF ix d)) srcsF)))

/-- What a query is answered that names no fact type: each such name. -/
def strangeF : Form := .pair (.const (.a "refused")) (.alpha (.pair (.const (.a "no fact type")) (.prim "id")))

/-- The same, where a fact type's name alone is answered by the store, which gives each row once, and a query that
names what is no fact type is refused by those names. -/
def queryF (ix : Obj) : Form := .cond (.comp (.prim "theta:has_key") (.pair (.sel 2) (.const ix))) (.prim "file:read")
  (.cond (.comp (.prim "null") (.comp (strangersF ix depth) (.sel 2))) (evaluatedF ix)
    (.comp strangeF (.comp (strangersF ix depth) (.sel 2))))

end Core.Ask
