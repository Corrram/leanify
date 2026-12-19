import GapPrimitiveCharacterConstructions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrimitiveCharacterConstructions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrimitiveCharacterConstructions "article.tex" using GapPrimitiveCharacterConstructions.Proofs
