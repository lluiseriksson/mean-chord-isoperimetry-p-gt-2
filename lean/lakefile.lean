import Lake
open Lake DSL

package MeanChordIsoperimetry where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib MeanChordIsoperimetry where
  roots := #[`MeanChordIsoperimetry]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
