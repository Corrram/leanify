import GapCochainShiftIdentities.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCochainShiftIdentities.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCochainShiftIdentities "article.tex" using GapCochainShiftIdentities.Proofs
