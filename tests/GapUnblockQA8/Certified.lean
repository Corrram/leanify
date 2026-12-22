import GapUnblockQA8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA8 "article.tex" using GapUnblockQA8.Proofs
