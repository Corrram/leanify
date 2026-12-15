import GapUnblockQA9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA9 "article.tex" using GapUnblockQA9.Proofs
