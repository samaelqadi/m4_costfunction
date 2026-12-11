@echo off
setlocal
cd /d "%~dp0"
set M4_TEST_BACKEND=python
python -m unittest -v test_costfunction
if errorlevel 1 exit /b 1
python run_costfunction.py --backend python < example_requests.jsonl
if errorlevel 1 exit /b 1
