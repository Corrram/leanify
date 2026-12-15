import GapUnblockQA15.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA15.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA15 "article.tex" using GapUnblockQA15.Proofs
