import GapSubrepresentationConversions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubrepresentationConversions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubrepresentationConversions "article.tex" using GapSubrepresentationConversions.Proofs
