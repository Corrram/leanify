import GapPrefiberedCartesianMapValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrefiberedCartesianMapValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrefiberedCartesianMapValues "article.tex" using GapPrefiberedCartesianMapValues.Proofs
