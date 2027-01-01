# Content Management

<!-- Exercises: rich value types, frequency constraints, set comparison (XO/OR),
mandatory roles, 1:1 relationships, symmetric/asymmetric ring constraints,
derivation rules with CWA/OWA, multiple constraint modalities. -->

## Entity Types

Article(.Slug) is an entity type.
Author(.Handle) is an entity type.
MediaAsset(.Asset Id) is an entity type.

## Value Types

Slug is a value type.
Handle is a value type.
Asset Id is a value type.
Headline is a value type.
Excerpt is a value type.
Content Body is a value type.
Publish Date is a value type.
Word Count is a value type.
Article Count is a value type.
Media Type is a value type.
  The possible values of Media Type are 'image', 'video', 'audio', 'document'.
File URL is a value type.
Alt Text is a value type.
Bio is a value type.
Display Name is a value type.
Avatar URL is a value type.

## Readings

### Author

Author has Display Name.
  Each Author has exactly one Display Name.

Author has Bio.
  Each Author has at most one Bio.

Author has Avatar URL.
  Each Author has at most one Avatar URL.

### Article

Article has Headline.
  Each Article has exactly one Headline.

Article has Excerpt.
  Each Article has at most one Excerpt.

Article has Content Body.
  Each Article has at most one Content Body.

Article has Publish Date.
  Each Article has at most one Publish Date.

Article has Word Count.
  Each Article has at most one Word Count.

Article is written by Author.
  Each Article is written by exactly one Author.
  It is possible that some Author writes more than one Article.

Article features MediaAsset.
  It is possible that some Article features more than one MediaAsset.
  In each population of Article features MediaAsset, each Article, MediaAsset combination occurs at most once.

Article is related to Article.
  In each population of Article is related to Article, each Article, Article combination occurs at most once.
  No Article is related to itself.
  If Article1 is related to Article2 then Article2 is related to Article1.

Article is submitted.
Article is approved.
Article is sent back.
Article is archived.

<!-- A process does not loop. What comes after an article that was sent back or archived is an article of its own, and
says which one it revises. -->

Article revises Article.
  Each Article revises at most one Article.
  Article revises Article is acyclic.

### Media Asset

MediaAsset has File URL.
  Each MediaAsset has exactly one File URL.

MediaAsset has Media Type.
  Each MediaAsset has exactly one Media Type.

MediaAsset has Alt Text.
  Each MediaAsset has at most one Alt Text.

## Constraints

<!-- An obligation that is about a status: it is a warning as long as it is not met. -->

It is obligatory that if some Article is currently in Status 'Published' then that Article has some Content Body.
It is obligatory that each MediaAsset has some Alt Text.

## Derivation Rules

Author has Article Count. *
  Each Author has at most one Article Count.
* Author has Article Count iff Article Count is the count of Article where that Article is written by that Author.

Author is prolific. *
* Author is prolific iff that Author has some Article Count that is at least 10.

## Instance Facts

### Article State Machine

State Machine Definition 'Article' is for Object Type 'Article'.
Status 'Draft' is initial in State Machine Definition 'Article'.
Status 'Sent Back' is terminal in State Machine Definition 'Article'.
Status 'Archived' is terminal in State Machine Definition 'Article'.

Transition 'submit' is defined in State Machine Definition 'Article'.
Transition 'submit' is from Status 'Draft'.
Transition 'submit' is to Status 'In Review'.
Transition 'submit' is triggered by Event Type 'Article is submitted'.

Transition 'publish' is defined in State Machine Definition 'Article'.
Transition 'publish' is from Status 'In Review'.
Transition 'publish' is to Status 'Published'.
Transition 'publish' is triggered by Event Type 'Article is approved'.

Transition 'send back' is defined in State Machine Definition 'Article'.
Transition 'send back' is from Status 'In Review'.
Transition 'send back' is to Status 'Sent Back'.
Transition 'send back' is triggered by Event Type 'Article is sent back'.

Transition 'archive' is defined in State Machine Definition 'Article'.
Transition 'archive' is from Status 'Published'.
Transition 'archive' is to Status 'Archived'.
Transition 'archive' is triggered by Event Type 'Article is archived'.
