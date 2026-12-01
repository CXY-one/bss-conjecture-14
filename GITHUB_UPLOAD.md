# GitHub upload checklist

The repository is intentionally local-only at this stage. No remote URL or credentials are configured, and no push has been performed.

From this directory, review the staged file list and create the first commit after setting the author identity you want associated with the repository.

```powershell
git status
git diff --cached --stat
git config user.name "Your Name"
git config user.email "you@example.org"
git commit -m "Add BSS Conjecture 14 computations and Lean checks"
git branch -M main
git remote add origin https://github.com/OWNER/REPOSITORY.git
git push -u origin main
```

The repository currently contains no `.lake` build output, Python bytecode, or editor metadata. The source snapshots and author-provided files are retained with attribution and SHA-256 records. No license is declared because this bundle includes third-party source material whose original terms were not supplied.
