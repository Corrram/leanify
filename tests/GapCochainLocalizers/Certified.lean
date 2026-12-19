import GapCochainLocalizers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCochainLocalizers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCochainLocalizers "article.tex" using GapCochainLocalizers.Proofs
