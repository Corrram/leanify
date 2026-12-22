import GapFinitePartitionCarriers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFinitePartitionCarriers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFinitePartitionCarriers "article.tex" using GapFinitePartitionCarriers.Proofs
