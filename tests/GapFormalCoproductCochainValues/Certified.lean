import GapFormalCoproductCochainValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFormalCoproductCochainValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFormalCoproductCochainValues "article.tex" using GapFormalCoproductCochainValues.Proofs
