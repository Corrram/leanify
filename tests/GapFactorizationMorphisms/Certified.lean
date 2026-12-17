import GapFactorizationMorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFactorizationMorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFactorizationMorphisms "article.tex" using GapFactorizationMorphisms.Proofs
