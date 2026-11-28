import LambdaHost.Syntax

-- The kernel, read as written by Lean's own parser, in the order every host reads it: its definitions, its unit tests, then
-- its forms. Each file is a part of this entry, relative to it.
PART("../../kernel");
PART("../../kernel.tests");
PART("../../kernel.forms");

lambda_table kernelDefs
