import GapUnblockJB522.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB522.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB522 "article.tex" using GapUnblockJB522.Proofs
