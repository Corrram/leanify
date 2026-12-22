import GapAdjunctionBicategoryAssociativity.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjunctionBicategoryAssociativity.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjunctionBicategoryAssociativity "article.tex" using GapAdjunctionBicategoryAssociativity.Proofs
