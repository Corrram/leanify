import GapNonunitalStarOrderEmbedding.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNonunitalStarOrderEmbedding.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNonunitalStarOrderEmbedding "article.tex" using GapNonunitalStarOrderEmbedding.Proofs
