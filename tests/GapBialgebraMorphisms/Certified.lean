import GapBialgebraMorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBialgebraMorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBialgebraMorphisms "article.tex" using GapBialgebraMorphisms.Proofs
