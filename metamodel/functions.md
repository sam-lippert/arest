# Functions That Predicates Carry

<!-- A fact type is a function (core.md: Fact Type is a subtype of Event Type, and Event Type of Function), so its
     Implementation says how its facts are had. The population of a fact type here is not stored and no fact of it is
     entered: it is what the function answers, as Curland, Halpin and Stirewalt's algorithmic fact types are implicitly
     populated (2009, 3.2). A rule reads one as it reads any fact type, `and that Amount1 is that Amount2 times that
     Quantity`, a noun of its own in each role that says Value, and the function is applied to the values the rule's
     other clauses bind in one row.

     The uniqueness constraint says which role the function answers: the one its other roles determine. A fact type
     with none is a test, whose function answers whether the fact holds.

     An Implementation is Backus's: a name of a definition of lambda/base, or a form over them and the primitives, as
     lambda writes it, applied to the other roles' values in their order (Core.Fn). An application declares functions of
     its own the same way. Where a function has no value, as a quotient by zero has none, the rule derives nothing. -->

## Fact Types

### Numbers, exact to fourteen significant digits and rounded half away from zero

Value is Value plus Value. *
  For each Value and Value, at most one Value is that Value plus that Value.
Value is Value minus Value. *
  For each Value and Value, at most one Value is that Value minus that Value.
Value is Value times Value. *
  For each Value and Value, at most one Value is that Value times that Value.
Value is Value divided by Value. *
  For each Value and Value, at most one Value is that Value divided by that Value.
Value is Value rounded to Scale decimals. *
  For each Value and Scale, at most one Value is that Value rounded to that Scale decimals.

### Text

Value is Value followed by Value. *
  For each Value and Value, at most one Value is that Value followed by that Value.
Value starts with Value. *

### Time: an instant is its ISO 8601 text in UTC, or a date alone

Value is Value days after Value. *
  For each Value and Value, at most one Value is that Value days after that Value.
Value is Value hours after Value. *
  For each Value and Value, at most one Value is that Value hours after that Value.
Value is Value minutes after Value. *
  For each Value and Value, at most one Value is that Value minutes after that Value.
Value is Value seconds after Value. *
  For each Value and Value, at most one Value is that Value seconds after that Value.
Value is Value days before Value. *
  For each Value and Value, at most one Value is that Value days before that Value.

## Instance Facts

Function 'ValueIsValuePlusValue' has Implementation 'value:plus'.
Function 'ValueIsValueMinusValue' has Implementation 'value:minus'.
Function 'ValueIsValueTimesValue' has Implementation 'value:times'.
Function 'ValueIsValueDividedByValue' has Implementation 'value:over'.
Function 'ValueIsValueRoundedToScaleDecimals' has Implementation 'value:rounded'.
Function 'ValueIsValueFollowedByValue' has Implementation 'text:join'.
Function 'ValueStartsWithValue' has Implementation 'text:starts'.
Function 'ValueIsValueDaysAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(86400))))'.
Function 'ValueIsValueHoursAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(3600))))'.
Function 'ValueIsValueMinutesAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(60))))'.
Function 'ValueIsValueSecondsAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(1))))'.
Function 'ValueIsValueDaysBeforeValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), S(A("COMP"), A("value:minus"), S(A("CONS"), K(A("0")), N(1))), K(N(86400))))'.

Domain 'functions' has Description 'Fact types a function calculates: arithmetic, text and time, for rules to read.'.
