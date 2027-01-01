# Lesson H6: A fact as a thing

**Goal:** Say something about a fact.
**Before:** H5

A product contains a material. How much of it is a fact about that fact: not about the product, and not about the material. So give the fact a name of its own. The sentence says which fact type it is, and from then on you can speak of its instances.

Do this only where nothing smaller than the whole fact is unique. Had each product one material, the share would be the product's.

## Do it

~~~ readings
Material(.Material Name) is an entity type.
Material Name is a value type.
Share is a value type.
Product contains Material.
  In each population of Product contains Material, each Product, Material combination occurs at most once.
Ingredient objectifies "Product contains Material".
Ingredient has Share.
  Each Ingredient has at most one Share.
~~~

The fact is entered under its name, and its identifier is its values joined by a dot:

~~~ assert
[[["Ingredient", "w-1", "steel"], ["IngredientHasShare", "w-1.steel", "80"]]]
~~~

## Check

~~~ expect
Ingredient 'w-1.steel' has what Share?
= 80
~~~

**Next:** [H7: A state machine](07-state-machine.md)
