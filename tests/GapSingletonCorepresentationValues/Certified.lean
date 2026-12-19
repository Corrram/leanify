import GapSingletonCorepresentationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSingletonCorepresentationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSingletonCorepresentationValues "article.tex" using GapSingletonCorepresentationValues.Proofs
