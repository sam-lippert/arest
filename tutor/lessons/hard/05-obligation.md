# Lesson H5: An obligation

**Goal:** Say what ought to be, and see that it warns where a necessity refuses.
**Before:** H4

`Each Order has exactly one Amount` is a necessity: a write that breaks it is refused. Policy is different. Somebody may have a good reason to break it, and you want to know. So say `It is obligatory that` or `It is forbidden that` before the sentence. The write is stored, and its answer carries the warning.

## Do it

~~~ readings
Customer is in good standing.
It is obligatory that if some Order was placed by some Customer then that Customer is in good standing.
~~~

~~~ assert
["Customer 'acme' is in good standing.", "Customer 'globex' is in good standing."]
~~~

`validate` lists every obligation that is not met, with the facts that show it:

~~~ validate
[]
~~~

## Check

Initech's order is there all the same:

~~~ expect
Customer 'initech' is in good standing?
= no
what Order was placed by Customer 'initech'?
= initech-1
~~~

**Next:** [H6: A fact as a thing](06-objectification.md)
