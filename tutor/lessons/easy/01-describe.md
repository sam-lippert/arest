# Lesson E1: Describe your app

**Goal:** Turn a description in plain sentences into an app that you can ask.
**Before:** nothing

You don't program your app. You describe it, and the sentences are the app. "I want to track orders with customers and amounts" becomes four sentences that say so exactly: which things there are and how each is identified, and what may be said of them.

An agent can write these sentences for you from what you tell it. Read them back: each says one thing, and you can tell whether it is true of your business.

## Do it

~~~ readings
Customer(.Customer Name) is an entity type.
Order(.Order Number) is an entity type.
Amount is a value type.
Order was placed by Customer.
  Each Order was placed by exactly one Customer.
Order has Amount.
  Each Order has exactly one Amount.
~~~

## Check

Nobody has ordered anything yet, but the question can be asked already:

~~~ expect
what Order has what Amount?
= No Order, Amount
~~~

**Note:** The sentences stand in a file of the package, and a compile makes the app of them. Lesson [H8](../hard/08-change-a-running-app.md) changes an app that has facts in it.

**Next:** [E2: Ask a question](02-ask.md)
