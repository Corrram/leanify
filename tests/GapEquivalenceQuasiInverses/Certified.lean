import GapEquivalenceQuasiInverses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEquivalenceQuasiInverses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEquivalenceQuasiInverses "article.tex" using GapEquivalenceQuasiInverses.Proofs
