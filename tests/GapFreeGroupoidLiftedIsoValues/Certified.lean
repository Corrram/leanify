import GapFreeGroupoidLiftedIsoValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeGroupoidLiftedIsoValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeGroupoidLiftedIsoValues "article.tex" using GapFreeGroupoidLiftedIsoValues.Proofs
