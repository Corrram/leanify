import GapUnblockQA6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA6 "article.tex" using GapUnblockQA6.Proofs
