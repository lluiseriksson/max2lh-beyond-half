import Lake
open Lake DSL

package max2lh_beyond_half where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib Max2LhBeyondHalf where
  roots := #[`Max2LhBeyondHalf]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
