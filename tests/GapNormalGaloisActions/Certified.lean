import GapNormalGaloisActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNormalGaloisActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNormalGaloisActions "article.tex" using GapNormalGaloisActions.Proofs
