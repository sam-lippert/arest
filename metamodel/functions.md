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
Value is Value to the power of Value. *
  For each Value and Value, at most one Value is that Value to the power of that Value.
Value is the square root of Value. *
  For each Value, at most one Value is the square root of that Value.

### Text

Value is Value followed by Value. *
  For each Value and Value, at most one Value is that Value followed by that Value.
Value starts with Value. *
Value ends with Value. *
Value contains Value. *

### How a message is written: tests of a text that a rule about its style reads
<!-- A line is one that says something, and a word stands between spaces. Dashed: an em dash, an en dash, or a hyphen
     between two spaces. Marked up: a line that opens with a Markdown mark or a list number, or bold or code anywhere.
     A greeting line: a first line of at most four words, a Subject line set aside, that opens with an English greeting
     and has more after it. A closing: a last line of at most four words that ends in a comma or no stop, or of at most
     two words, and asks nothing. A title line: a Subject line, or a line between the first and the last of at most six
     words with no stop. -->
Value is dashed. *
Value is marked up. *
Value opens with a greeting line. *
Value ends with a closing. *
Value has a title line. *

### Addresses of the internet

Value is in address block Value. *
  <!-- Whether the address a text writes, or the host of a URL, lies in a block of addresses such as '10.0.0.0/8' or
       'fc00::/7' (RFC 4291). A host is read as a browser reads it (the URL Standard): 127.1, 0x7f.1 and 2130706433 write
       one address. The name localhost is the address 127.0.0.1; any other name says no address here. -->

### A sentence that says a fact, or asks for one

<!-- Such a sentence is a reading of a fact type with the value of each role in single quotes: Plan 'Starter' costs
     Monthly Price '29'. A quote in a value is written twice. One that asks says what before an object type in the place
     of its value: Plan 'Starter' costs what Monthly Price? Its wording is the reading, without the values, without what,
     without a hyphen that binds (first- Name) and without the mark at its end. Of a text whose quotes do not pair, or that opens with one, there is no wording and
     no place. A sentence answers one that asks if it says the same in the same words, with a value at each place that
     the other asks for. -->
Value is the wording of Value. *
  For each Value, at most one Value is the wording of that Value.
Value is given at Position in Value. *
  For each Position and Value, at most one Value is given at that Position in that Value.
Value is how many places Value has. *
  For each Value, at most one Value is how many places that Value has.
Value is open at Position. *
Value answers Value. *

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
Function 'ValueIsValueToThePowerOfValue' has Implementation 'value:power'.
Function 'ValueIsTheSquareRootOfValue' has Implementation 'S(A("COMP"), A("value:root"), N(1))'.
Function 'ValueIsValueFollowedByValue' has Implementation 'text:join'.
Function 'ValueStartsWithValue' has Implementation 'text:starts'.
Function 'ValueEndsWithValue' has Implementation 'text:ends'.
Function 'ValueContainsValue' has Implementation 'text:contains'.
Function 'ValueIsDashed' has Implementation 'S(A("COMP"), A("text:dashed"), N(1))'.
Function 'ValueIsMarkedUp' has Implementation 'S(A("COMP"), A("text:marked"), N(1))'.
Function 'ValueOpensWithAGreetingLine' has Implementation 'S(A("COMP"), A("text:greeted"), N(1))'.
Function 'ValueEndsWithAClosing' has Implementation 'S(A("COMP"), A("text:signed"), N(1))'.
Function 'ValueHasATitleLine' has Implementation 'S(A("COMP"), A("text:titled"), N(1))'.
Function 'ValueIsInAddressBlockValue' has Implementation 'net:in_block'.
Function 'ValueIsTheWordingOfValue' has Implementation 'S(A("COMP"), A("said:wording"), N(1))'.
Function 'ValueIsGivenAtPositionInValue' has Implementation 'said:value'.
Function 'ValueIsHowManyPlacesValueHas' has Implementation 'S(A("COMP"), A("said:count"), N(1))'.
Function 'ValueIsOpenAtPosition' has Implementation 'S(A("COMP"), A("said:open"), S(A("CONS"), N(2), N(1)))'.
Function 'ValueAnswersValue' has Implementation 'said:answers'.
Function 'ValueIsValueDaysAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(86400))))'.
Function 'ValueIsValueHoursAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(3600))))'.
Function 'ValueIsValueMinutesAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(60))))'.
Function 'ValueIsValueSecondsAfterValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), N(1), K(N(1))))'.
Function 'ValueIsValueDaysBeforeValue' has Implementation 'S(A("COMP"), A("time:shift"), S(A("CONS"), N(2), S(A("COMP"), A("value:minus"), S(A("CONS"), K(A("0")), N(1))), K(N(86400))))'.

Domain 'functions' has Description 'Fact types a function calculates: arithmetic, text and time, for rules to read.'.
