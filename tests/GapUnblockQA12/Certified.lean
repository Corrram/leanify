import GapUnblockQA12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA12 "article.tex" using GapUnblockQA12.Proofs
