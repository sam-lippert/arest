# Product Catalog

<!-- Exercises: entity types, value types, reference schemes, binary fact types,
uniqueness constraints, mandatory constraints, value constraints, subtypes,
objectification, CRUDL, field ordering. -->

## Entity Types

Product(.SKU) is an entity type.
Category(.Category Code) is an entity type.
Brand(.Brand Code) is an entity type.
Review(.id) is an entity type.
Shopper(.Email) is an entity type.

## Subtypes

DigitalProduct is a subtype of Product.
PhysicalProduct is a subtype of Product.

## Value Types

SKU is a value type.
Category Code is a value type.
Brand Code is a value type.
Brand Name is a value type.
Category Name is a value type.
Logo URL is a value type.
Product Name is a value type.
Description is a value type.
Price is a value type.
Currency is a value type.
  The possible values of Currency are 'USD', 'EUR', 'GBP', 'JPY', 'CAD'.
Weight is a value type.
Size is a value type.
  The possible values of Size are 'XS', 'S', 'M', 'L', 'XL', 'XXL'.
Color is a value type.
Rating is a value type.
  The possible values of Rating are 1 to 5.
Review Text is a value type.
Download URL is a value type.
Dimensions is a value type.
Stock Count is a value type.
Tag is a value type.

## Readings

### Product

Product has Product Name.
  Each Product has exactly one Product Name.

Product has Description.
  Each Product has at most one Description.

Product has Price.
  Each Product has exactly one Price.

Product has Currency.
  Each Product has exactly one Currency.

Product belongs to Category.
  Each Product belongs to at most one Category.
  It is possible that some Category has more than one Product.

Product is made by Brand.
  Each Product is made by at most one Brand.
  It is possible that some Brand makes more than one Product.

Product is active.

Product has Tag.
  It is possible that some Product has more than one Tag.
  In each population of Product has Tag, each Product, Tag combination occurs at most once.

### Category

Category has Category Name.
  Each Category has exactly one Category Name.

Category has parent Category.
  Each Category has at most one parent Category.

### Brand

Brand has Brand Name.
  Each Brand has exactly one Brand Name.

Brand has Description.
  Each Brand has at most one Description.

Brand has Logo URL.
  Each Brand has at most one Logo URL.

### Review

Review is for Product.
  Each Review is for exactly one Product.

Review has Rating.
  Each Review has exactly one Rating.

Review has Review Text.
  Each Review has at most one Review Text.

Review is by Shopper.
  Each Review is by exactly one Shopper.
  For each Product and Shopper, at most one Review is for that Product and is by that Shopper.

### Physical Product

PhysicalProduct has Weight.
  Each PhysicalProduct has at most one Weight.

PhysicalProduct has Dimensions.
  Each PhysicalProduct has at most one Dimensions.

PhysicalProduct has Stock Count.
  Each PhysicalProduct has at most one Stock Count.

### Digital Product

DigitalProduct has Download URL.
  Each DigitalProduct has exactly one Download URL.

### Product Variant

<!-- An objectification: a product in a size and a color is a thing of its own, with a price and a stock. -->

Product comes in Size and Color.

ProductVariant objectifies "Product comes in Size and Color".

ProductVariant has Price.
  Each ProductVariant has at most one Price.

ProductVariant has Stock Count.
  Each ProductVariant has at most one Stock Count.

## Constraints

### Ring constraints on the category hierarchy

Category has parent Category is irreflexive.
Category has parent Category is acyclic.

### An obligation warns and refuses nothing

It is obligatory that each Product has some Description.
It is forbidden that some Product is active and that Product has some Price that is less than 1.

### Every product is one of the two kinds, and none is both

For each Product, exactly one of the following holds: that Product is a DigitalProduct; that Product is a PhysicalProduct.

## Instance Facts

Category 'electronics' has Category Name 'Electronics'.
Category 'clothing' has Category Name 'Clothing'.
Category 'books' has Category Name 'Books'.
Category 'phones' has Category Name 'Phones'.
Category 'phones' has parent Category 'electronics'.
Category 'laptops' has Category Name 'Laptops'.
Category 'laptops' has parent Category 'electronics'.

Brand 'acme' has Brand Name 'Acme Corp'.
Brand 'globex' has Brand Name 'Globex Industries'.
