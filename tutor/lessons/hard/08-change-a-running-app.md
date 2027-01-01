# Lesson H8: Change a running app

**Goal:** Add a fact type, a default and a constraint to an app that has facts in it.
**Before:** H7

An app changes by its readings. Edit them, check them with `apps_check`, and compile them with `apps_compile`. The facts that were entered stay, the rules derive what is new, and every constraint is asked of all of it. Where the facts break a new constraint, the compile says which, and the app stays as it was.

What held before still holds: each answer still offers the steps that can be taken, and each value can still be explained.

## Do it

~~~ readings
Priority is a value type.
  The possible values of Priority are 'high', 'normal'.
Order has Priority. +
  Each Order has at most one Priority.
+ Order has Priority 'normal' if that Order has some Amount.
~~~

The value you enter takes the place of the default:

~~~ assert
["Order 'globex-1' has Priority 'high'."]
~~~

A sentence that the facts break is refused at the compile, and nothing changes:

~~~ readings refused
Each Customer has at most one Order Count.
It is impossible that some Order has some Amount that is less than 50.
~~~

## Check

~~~ expect
Order 'globex-1' has what Priority?
= high
Order 'acme-1' has what Priority?
= normal
Order 'globex-2' has what Amount?
= 9
~~~

**Next:** the larger apps in [readings](../../readings). Read one, compile it, and ask it something.
