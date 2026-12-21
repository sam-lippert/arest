import LambdaHost.Syntax

/-! The deployed definitions and forms share some atom names with the
lambda library. Keep their Lean declarations separate so we can read
both definition tables and test the translation between them. -/
namespace KernelTable

PART("../../kernel");
PART("../../kernel.forms");

lambda_table shipped

def defs : Std.HashMap String V := Std.HashMap.ofList
  (shipped.toList.filter fun (k,_) => k.startsWith "k:" || k == "CONST" || k == "CONS")

end KernelTable
