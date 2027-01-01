# Lesson H1: Declare an entity type

**Goal:** Say that there are products, and how each is identified.
**Before:** the medium track

An entity type names a kind of thing. Its reference scheme, in the brackets, says which value identifies one: `Product(.SKU)` means that a product is known by its SKU. A value type names a kind of value, which is written down as it is.

From this one sentence the app has a collection of products, a page for each, and a form to add one.

## Do it

~~~ readings
Product(.SKU) is an entity type.
SKU is a value type.
Product Name is a value type.
Product has Product Name.
  Each Product has at most one Product Name.
~~~

~~~ create
[{"Product": "w-1", "ProductHasProductName": "Widget"}]
~~~

## Check

~~~ expect
Product 'w-1' has what Product Name?
= Widget
~~~

**Next:** [H2: How many](02-uniqueness.md)
