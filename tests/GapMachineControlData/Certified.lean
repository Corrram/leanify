import GapMachineControlData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMachineControlData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMachineControlData "article.tex" using GapMachineControlData.Proofs
