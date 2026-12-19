import GapUnblockJB848.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB848.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB848 "article.tex" using GapUnblockJB848.Proofs
