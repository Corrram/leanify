import GapUnblockQA13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA13 "article.tex" using GapUnblockQA13.Proofs
