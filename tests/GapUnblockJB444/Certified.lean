import GapUnblockJB444.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB444.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB444 "article.tex" using GapUnblockJB444.Proofs
