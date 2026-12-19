import GapUnblockJB516.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB516.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB516 "article.tex" using GapUnblockJB516.Proofs
