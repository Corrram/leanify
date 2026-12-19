import GapFinitePartitionParts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFinitePartitionParts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFinitePartitionParts "article.tex" using GapFinitePartitionParts.Proofs
