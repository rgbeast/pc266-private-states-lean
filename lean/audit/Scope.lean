import FiniteStage
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false

-- A summable record with identity total and a nonpositive branch.
def signedRecord : RecordMap (Fin 1) (Fin 1) (Fin 2) where
  branch i X := if i = 0 then -X else X + X
  total X := X
  adds X := by
    simpa [Fin.sum_univ_two,← add_assoc] using
      hasSum_fintype (fun i : Fin 2 => if i = 0 then -X else X + X)

theorem signed_record_scope :
    signedRecord.total = id ∧ positiveJoint (identLoc (A := Fin 1)) ∧
    ¬ positiveJoint (signedRecord.branch 0 identLoc) := by
  refine ⟨rfl,⟨1,wire _,wire_gram.symm⟩,?_⟩
  intro h
  have t := diag_pos (show positiveOp (signedRecord.branch 0 identLoc) from h) 0
  norm_num [signedRecord,identLoc] at t
end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.signed_record_scope
