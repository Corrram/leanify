import GapUnblockQA10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA10 "article.tex" using GapUnblockQA10.Proofs
